-- trureturing-ref: 3b461d0bd2ce2178c3804e4a5ae7a24deeaac162
import Target
import D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

open Polynomial BlattnerAffine BlattnerFoldCount BlattnerOrdered
open D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture

private theorem blattnerContinuant_upstream (s : ℕ → ℤ) :
    (n i : ℕ) → blattnerContinuant s i n = BlattnerContinuants.signed s i n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, i => by
    rw [blattnerContinuant, BlattnerContinuants.signed_step,
      blattnerContinuant_upstream s (n + 1) i, blattnerContinuant_upstream s n i]

private theorem blattnerContinuant_congr (s t : ℕ → ℤ) :
    (n : ℕ) → (∀ j, j + 1 < n → s j = t j) →
      blattnerContinuant s 0 n = blattnerContinuant t 0 n
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, h => by
    have hn : s n = t n := h n (by omega)
    have hprev (j : ℕ) (hj : j + 1 < n + 1) : s j = t j :=
      h j (by omega)
    have hprevprev (j : ℕ) (hj : j + 1 < n) : s j = t j :=
      h j (by omega)
    simp only [blattnerContinuant, Nat.zero_add]
    rw [hn, blattnerContinuant_congr s t (n + 1) hprev,
      blattnerContinuant_congr s t n hprevprev]

private theorem blattnerDegree_upstream (K : ℕ) (w : BlattnerSignWord K) :
    blattnerDegree K w = degree K w := by
  change (blattnerContinuant (blattnerEdgeSign w) 0 (2 ^ K - 1)).natDegree =
    (BlattnerContinuants.signed (edgeSign w) 0 (2 ^ K - 1)).natDegree
  rw [← blattnerContinuant_upstream]
  have h (j : ℕ) (hj : j + 1 < 2 ^ K - 1) :
      blattnerEdgeSign w j = edgeSign w j := by
    have hbound : j < 2 ^ K - 2 := by omega
    cases hw : w ⟨j, hbound⟩ <;> simp [blattnerEdgeSign, edgeSign, sign, hbound, hw]
  rw [blattnerContinuant_congr _ _ _ h]

private theorem blattnerZeroMultiplicity_upstream (K : ℕ) (w : BlattnerSignWord K) :
    blattnerZeroMultiplicity K w = zeroMultiplicity K w := by
  have hentry : blattnerEntry w = entry w := rfl
  have hmat : blattnerTridiagonal (2 ^ K - 1) (entry w) =
      corlessMatrix (2 ^ K - 1) (entry w) := by
    apply Matrix.ext
    intro row col
    simp only [blattnerTridiagonal, corlessMatrix, Matrix.of_apply]
    split_ifs <;> first | rfl | omega
  simp only [blattnerZeroMultiplicity, zeroMultiplicity, hentry, hmat]

theorem wishpool_solution : wishpool_target_prop := by
  intro K hK
  simpa only [blattnerDegree_upstream, blattnerZeroMultiplicity_upstream] using
    D5.S3.Combinatorics.SpectralGraph.Blattner.BlattnerConjecture.result K hK
