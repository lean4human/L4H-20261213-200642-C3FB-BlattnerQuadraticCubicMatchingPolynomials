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

open BlattnerContinuants BlattnerBounds

private abbrev sixRangeChecks (start count : ℕ) : Prop :=
  (List.range' start count).all radialCheckSix = true

private theorem sixRangeChecks_append (start left right : ℕ)
    (hLeft : sixRangeChecks start left) (hRight : sixRangeChecks (start + left) right) :
    sixRangeChecks start (left + right) := by
  unfold sixRangeChecks at hLeft hRight ⊢
  rw [← List.range'_append_1 (s := start) (m := left) (n := right), List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨hLeft, hRight⟩

-- Every coordinate is checked in a closed block of 32.
-- The joins only combine the already proved Boolean facts.

private theorem sixCheck_00000 : sixRangeChecks 0 32 := by
  decide +kernel

private theorem sixCheck_00032 : sixRangeChecks 32 32 := by
  decide +kernel

private theorem sixCheck_00064 : sixRangeChecks 64 32 := by
  decide +kernel

private theorem sixCheck_00096 : sixRangeChecks 96 32 := by
  decide +kernel

private theorem sixCheck_00128 : sixRangeChecks 128 32 := by
  decide +kernel

private theorem sixCheck_00160 : sixRangeChecks 160 32 := by
  decide +kernel

private theorem sixCheck_00192 : sixRangeChecks 192 32 := by
  decide +kernel

private theorem sixCheck_00224 : sixRangeChecks 224 32 := by
  decide +kernel

private theorem sixCheck_00256 : sixRangeChecks 256 32 := by
  decide +kernel

private theorem sixCheck_00288 : sixRangeChecks 288 32 := by
  decide +kernel

private theorem sixCheck_00320 : sixRangeChecks 320 32 := by
  decide +kernel

private theorem sixCheck_00352 : sixRangeChecks 352 32 := by
  decide +kernel

private theorem sixCheck_00384 : sixRangeChecks 384 32 := by
  decide +kernel

private theorem sixCheck_00416 : sixRangeChecks 416 32 := by
  decide +kernel

private theorem sixCheck_00448 : sixRangeChecks 448 32 := by
  decide +kernel

private theorem sixCheck_00480 : sixRangeChecks 480 32 := by
  decide +kernel

private theorem sixGroup_00000 : sixRangeChecks 0 512 :=
  (sixRangeChecks_append 0 256 256
    (sixRangeChecks_append 0 128 128
      (sixRangeChecks_append 0 64 64
        (sixRangeChecks_append 0 32 32
          sixCheck_00000
          sixCheck_00032)
        (sixRangeChecks_append 64 32 32
          sixCheck_00064
          sixCheck_00096))
      (sixRangeChecks_append 128 64 64
        (sixRangeChecks_append 128 32 32
          sixCheck_00128
          sixCheck_00160)
        (sixRangeChecks_append 192 32 32
          sixCheck_00192
          sixCheck_00224)))
    (sixRangeChecks_append 256 128 128
      (sixRangeChecks_append 256 64 64
        (sixRangeChecks_append 256 32 32
          sixCheck_00256
          sixCheck_00288)
        (sixRangeChecks_append 320 32 32
          sixCheck_00320
          sixCheck_00352))
      (sixRangeChecks_append 384 64 64
        (sixRangeChecks_append 384 32 32
          sixCheck_00384
          sixCheck_00416)
        (sixRangeChecks_append 448 32 32
          sixCheck_00448
          sixCheck_00480))))

private theorem sixCheck_00512 : sixRangeChecks 512 32 := by
  decide +kernel

private theorem sixCheck_00544 : sixRangeChecks 544 32 := by
  decide +kernel

private theorem sixCheck_00576 : sixRangeChecks 576 32 := by
  decide +kernel

private theorem sixCheck_00608 : sixRangeChecks 608 32 := by
  decide +kernel

private theorem sixCheck_00640 : sixRangeChecks 640 32 := by
  decide +kernel

private theorem sixCheck_00672 : sixRangeChecks 672 32 := by
  decide +kernel

private theorem sixCheck_00704 : sixRangeChecks 704 32 := by
  decide +kernel

private theorem sixCheck_00736 : sixRangeChecks 736 32 := by
  decide +kernel

private theorem sixCheck_00768 : sixRangeChecks 768 32 := by
  decide +kernel

private theorem sixCheck_00800 : sixRangeChecks 800 32 := by
  decide +kernel

private theorem sixCheck_00832 : sixRangeChecks 832 32 := by
  decide +kernel

private theorem sixCheck_00864 : sixRangeChecks 864 32 := by
  decide +kernel

private theorem sixCheck_00896 : sixRangeChecks 896 32 := by
  decide +kernel

private theorem sixCheck_00928 : sixRangeChecks 928 32 := by
  decide +kernel

private theorem sixCheck_00960 : sixRangeChecks 960 32 := by
  decide +kernel

private theorem sixCheck_00992 : sixRangeChecks 992 32 := by
  decide +kernel

private theorem sixGroup_00512 : sixRangeChecks 512 512 :=
  (sixRangeChecks_append 512 256 256
    (sixRangeChecks_append 512 128 128
      (sixRangeChecks_append 512 64 64
        (sixRangeChecks_append 512 32 32
          sixCheck_00512
          sixCheck_00544)
        (sixRangeChecks_append 576 32 32
          sixCheck_00576
          sixCheck_00608))
      (sixRangeChecks_append 640 64 64
        (sixRangeChecks_append 640 32 32
          sixCheck_00640
          sixCheck_00672)
        (sixRangeChecks_append 704 32 32
          sixCheck_00704
          sixCheck_00736)))
    (sixRangeChecks_append 768 128 128
      (sixRangeChecks_append 768 64 64
        (sixRangeChecks_append 768 32 32
          sixCheck_00768
          sixCheck_00800)
        (sixRangeChecks_append 832 32 32
          sixCheck_00832
          sixCheck_00864))
      (sixRangeChecks_append 896 64 64
        (sixRangeChecks_append 896 32 32
          sixCheck_00896
          sixCheck_00928)
        (sixRangeChecks_append 960 32 32
          sixCheck_00960
          sixCheck_00992))))

private theorem sixCheck_01024 : sixRangeChecks 1024 32 := by
  decide +kernel

private theorem sixCheck_01056 : sixRangeChecks 1056 32 := by
  decide +kernel

private theorem sixCheck_01088 : sixRangeChecks 1088 32 := by
  decide +kernel

private theorem sixCheck_01120 : sixRangeChecks 1120 32 := by
  decide +kernel

private theorem sixCheck_01152 : sixRangeChecks 1152 32 := by
  decide +kernel

private theorem sixCheck_01184 : sixRangeChecks 1184 32 := by
  decide +kernel

private theorem sixCheck_01216 : sixRangeChecks 1216 32 := by
  decide +kernel

private theorem sixCheck_01248 : sixRangeChecks 1248 32 := by
  decide +kernel

private theorem sixCheck_01280 : sixRangeChecks 1280 32 := by
  decide +kernel

private theorem sixCheck_01312 : sixRangeChecks 1312 32 := by
  decide +kernel

private theorem sixCheck_01344 : sixRangeChecks 1344 32 := by
  decide +kernel

private theorem sixCheck_01376 : sixRangeChecks 1376 32 := by
  decide +kernel

private theorem sixCheck_01408 : sixRangeChecks 1408 32 := by
  decide +kernel

private theorem sixCheck_01440 : sixRangeChecks 1440 32 := by
  decide +kernel

private theorem sixCheck_01472 : sixRangeChecks 1472 32 := by
  decide +kernel

private theorem sixCheck_01504 : sixRangeChecks 1504 32 := by
  decide +kernel

private theorem sixGroup_01024 : sixRangeChecks 1024 512 :=
  (sixRangeChecks_append 1024 256 256
    (sixRangeChecks_append 1024 128 128
      (sixRangeChecks_append 1024 64 64
        (sixRangeChecks_append 1024 32 32
          sixCheck_01024
          sixCheck_01056)
        (sixRangeChecks_append 1088 32 32
          sixCheck_01088
          sixCheck_01120))
      (sixRangeChecks_append 1152 64 64
        (sixRangeChecks_append 1152 32 32
          sixCheck_01152
          sixCheck_01184)
        (sixRangeChecks_append 1216 32 32
          sixCheck_01216
          sixCheck_01248)))
    (sixRangeChecks_append 1280 128 128
      (sixRangeChecks_append 1280 64 64
        (sixRangeChecks_append 1280 32 32
          sixCheck_01280
          sixCheck_01312)
        (sixRangeChecks_append 1344 32 32
          sixCheck_01344
          sixCheck_01376))
      (sixRangeChecks_append 1408 64 64
        (sixRangeChecks_append 1408 32 32
          sixCheck_01408
          sixCheck_01440)
        (sixRangeChecks_append 1472 32 32
          sixCheck_01472
          sixCheck_01504))))

private theorem sixCheck_01536 : sixRangeChecks 1536 32 := by
  decide +kernel

private theorem sixCheck_01568 : sixRangeChecks 1568 32 := by
  decide +kernel

private theorem sixCheck_01600 : sixRangeChecks 1600 32 := by
  decide +kernel

private theorem sixCheck_01632 : sixRangeChecks 1632 32 := by
  decide +kernel

private theorem sixCheck_01664 : sixRangeChecks 1664 32 := by
  decide +kernel

private theorem sixCheck_01696 : sixRangeChecks 1696 32 := by
  decide +kernel

private theorem sixCheck_01728 : sixRangeChecks 1728 32 := by
  decide +kernel

private theorem sixCheck_01760 : sixRangeChecks 1760 32 := by
  decide +kernel

private theorem sixCheck_01792 : sixRangeChecks 1792 32 := by
  decide +kernel

private theorem sixCheck_01824 : sixRangeChecks 1824 32 := by
  decide +kernel

private theorem sixCheck_01856 : sixRangeChecks 1856 32 := by
  decide +kernel

private theorem sixCheck_01888 : sixRangeChecks 1888 32 := by
  decide +kernel

private theorem sixCheck_01920 : sixRangeChecks 1920 32 := by
  decide +kernel

private theorem sixCheck_01952 : sixRangeChecks 1952 32 := by
  decide +kernel

private theorem sixCheck_01984 : sixRangeChecks 1984 32 := by
  decide +kernel

private theorem sixCheck_02016 : sixRangeChecks 2016 32 := by
  decide +kernel

private theorem sixGroup_01536 : sixRangeChecks 1536 512 :=
  (sixRangeChecks_append 1536 256 256
    (sixRangeChecks_append 1536 128 128
      (sixRangeChecks_append 1536 64 64
        (sixRangeChecks_append 1536 32 32
          sixCheck_01536
          sixCheck_01568)
        (sixRangeChecks_append 1600 32 32
          sixCheck_01600
          sixCheck_01632))
      (sixRangeChecks_append 1664 64 64
        (sixRangeChecks_append 1664 32 32
          sixCheck_01664
          sixCheck_01696)
        (sixRangeChecks_append 1728 32 32
          sixCheck_01728
          sixCheck_01760)))
    (sixRangeChecks_append 1792 128 128
      (sixRangeChecks_append 1792 64 64
        (sixRangeChecks_append 1792 32 32
          sixCheck_01792
          sixCheck_01824)
        (sixRangeChecks_append 1856 32 32
          sixCheck_01856
          sixCheck_01888))
      (sixRangeChecks_append 1920 64 64
        (sixRangeChecks_append 1920 32 32
          sixCheck_01920
          sixCheck_01952)
        (sixRangeChecks_append 1984 32 32
          sixCheck_01984
          sixCheck_02016))))

private theorem sixCheck_02048 : sixRangeChecks 2048 32 := by
  decide +kernel

private theorem sixCheck_02080 : sixRangeChecks 2080 32 := by
  decide +kernel

private theorem sixCheck_02112 : sixRangeChecks 2112 32 := by
  decide +kernel

private theorem sixCheck_02144 : sixRangeChecks 2144 32 := by
  decide +kernel

private theorem sixCheck_02176 : sixRangeChecks 2176 32 := by
  decide +kernel

private theorem sixCheck_02208 : sixRangeChecks 2208 32 := by
  decide +kernel

private theorem sixCheck_02240 : sixRangeChecks 2240 32 := by
  decide +kernel

private theorem sixCheck_02272 : sixRangeChecks 2272 32 := by
  decide +kernel

private theorem sixCheck_02304 : sixRangeChecks 2304 32 := by
  decide +kernel

private theorem sixCheck_02336 : sixRangeChecks 2336 32 := by
  decide +kernel

private theorem sixCheck_02368 : sixRangeChecks 2368 32 := by
  decide +kernel

private theorem sixCheck_02400 : sixRangeChecks 2400 32 := by
  decide +kernel

private theorem sixCheck_02432 : sixRangeChecks 2432 32 := by
  decide +kernel

private theorem sixCheck_02464 : sixRangeChecks 2464 32 := by
  decide +kernel

private theorem sixCheck_02496 : sixRangeChecks 2496 32 := by
  decide +kernel

private theorem sixCheck_02528 : sixRangeChecks 2528 32 := by
  decide +kernel

private theorem sixGroup_02048 : sixRangeChecks 2048 512 :=
  (sixRangeChecks_append 2048 256 256
    (sixRangeChecks_append 2048 128 128
      (sixRangeChecks_append 2048 64 64
        (sixRangeChecks_append 2048 32 32
          sixCheck_02048
          sixCheck_02080)
        (sixRangeChecks_append 2112 32 32
          sixCheck_02112
          sixCheck_02144))
      (sixRangeChecks_append 2176 64 64
        (sixRangeChecks_append 2176 32 32
          sixCheck_02176
          sixCheck_02208)
        (sixRangeChecks_append 2240 32 32
          sixCheck_02240
          sixCheck_02272)))
    (sixRangeChecks_append 2304 128 128
      (sixRangeChecks_append 2304 64 64
        (sixRangeChecks_append 2304 32 32
          sixCheck_02304
          sixCheck_02336)
        (sixRangeChecks_append 2368 32 32
          sixCheck_02368
          sixCheck_02400))
      (sixRangeChecks_append 2432 64 64
        (sixRangeChecks_append 2432 32 32
          sixCheck_02432
          sixCheck_02464)
        (sixRangeChecks_append 2496 32 32
          sixCheck_02496
          sixCheck_02528))))

private theorem sixCheck_02560 : sixRangeChecks 2560 32 := by
  decide +kernel

private theorem sixCheck_02592 : sixRangeChecks 2592 32 := by
  decide +kernel

private theorem sixCheck_02624 : sixRangeChecks 2624 32 := by
  decide +kernel

private theorem sixCheck_02656 : sixRangeChecks 2656 32 := by
  decide +kernel

private theorem sixCheck_02688 : sixRangeChecks 2688 32 := by
  decide +kernel

private theorem sixCheck_02720 : sixRangeChecks 2720 32 := by
  decide +kernel

private theorem sixCheck_02752 : sixRangeChecks 2752 32 := by
  decide +kernel

private theorem sixCheck_02784 : sixRangeChecks 2784 32 := by
  decide +kernel

private theorem sixCheck_02816 : sixRangeChecks 2816 32 := by
  decide +kernel

private theorem sixCheck_02848 : sixRangeChecks 2848 32 := by
  decide +kernel

private theorem sixCheck_02880 : sixRangeChecks 2880 32 := by
  decide +kernel

private theorem sixCheck_02912 : sixRangeChecks 2912 32 := by
  decide +kernel

private theorem sixCheck_02944 : sixRangeChecks 2944 32 := by
  decide +kernel

private theorem sixCheck_02976 : sixRangeChecks 2976 32 := by
  decide +kernel

private theorem sixCheck_03008 : sixRangeChecks 3008 32 := by
  decide +kernel

private theorem sixCheck_03040 : sixRangeChecks 3040 32 := by
  decide +kernel

private theorem sixGroup_02560 : sixRangeChecks 2560 512 :=
  (sixRangeChecks_append 2560 256 256
    (sixRangeChecks_append 2560 128 128
      (sixRangeChecks_append 2560 64 64
        (sixRangeChecks_append 2560 32 32
          sixCheck_02560
          sixCheck_02592)
        (sixRangeChecks_append 2624 32 32
          sixCheck_02624
          sixCheck_02656))
      (sixRangeChecks_append 2688 64 64
        (sixRangeChecks_append 2688 32 32
          sixCheck_02688
          sixCheck_02720)
        (sixRangeChecks_append 2752 32 32
          sixCheck_02752
          sixCheck_02784)))
    (sixRangeChecks_append 2816 128 128
      (sixRangeChecks_append 2816 64 64
        (sixRangeChecks_append 2816 32 32
          sixCheck_02816
          sixCheck_02848)
        (sixRangeChecks_append 2880 32 32
          sixCheck_02880
          sixCheck_02912))
      (sixRangeChecks_append 2944 64 64
        (sixRangeChecks_append 2944 32 32
          sixCheck_02944
          sixCheck_02976)
        (sixRangeChecks_append 3008 32 32
          sixCheck_03008
          sixCheck_03040))))

private theorem sixCheck_03072 : sixRangeChecks 3072 32 := by
  decide +kernel

private theorem sixCheck_03104 : sixRangeChecks 3104 32 := by
  decide +kernel

private theorem sixCheck_03136 : sixRangeChecks 3136 32 := by
  decide +kernel

private theorem sixCheck_03168 : sixRangeChecks 3168 32 := by
  decide +kernel

private theorem sixCheck_03200 : sixRangeChecks 3200 32 := by
  decide +kernel

private theorem sixCheck_03232 : sixRangeChecks 3232 32 := by
  decide +kernel

private theorem sixCheck_03264 : sixRangeChecks 3264 32 := by
  decide +kernel

private theorem sixCheck_03296 : sixRangeChecks 3296 32 := by
  decide +kernel

private theorem sixCheck_03328 : sixRangeChecks 3328 32 := by
  decide +kernel

private theorem sixCheck_03360 : sixRangeChecks 3360 32 := by
  decide +kernel

private theorem sixCheck_03392 : sixRangeChecks 3392 32 := by
  decide +kernel

private theorem sixCheck_03424 : sixRangeChecks 3424 32 := by
  decide +kernel

private theorem sixCheck_03456 : sixRangeChecks 3456 32 := by
  decide +kernel

private theorem sixCheck_03488 : sixRangeChecks 3488 32 := by
  decide +kernel

private theorem sixCheck_03520 : sixRangeChecks 3520 32 := by
  decide +kernel

private theorem sixCheck_03552 : sixRangeChecks 3552 32 := by
  decide +kernel

private theorem sixGroup_03072 : sixRangeChecks 3072 512 :=
  (sixRangeChecks_append 3072 256 256
    (sixRangeChecks_append 3072 128 128
      (sixRangeChecks_append 3072 64 64
        (sixRangeChecks_append 3072 32 32
          sixCheck_03072
          sixCheck_03104)
        (sixRangeChecks_append 3136 32 32
          sixCheck_03136
          sixCheck_03168))
      (sixRangeChecks_append 3200 64 64
        (sixRangeChecks_append 3200 32 32
          sixCheck_03200
          sixCheck_03232)
        (sixRangeChecks_append 3264 32 32
          sixCheck_03264
          sixCheck_03296)))
    (sixRangeChecks_append 3328 128 128
      (sixRangeChecks_append 3328 64 64
        (sixRangeChecks_append 3328 32 32
          sixCheck_03328
          sixCheck_03360)
        (sixRangeChecks_append 3392 32 32
          sixCheck_03392
          sixCheck_03424))
      (sixRangeChecks_append 3456 64 64
        (sixRangeChecks_append 3456 32 32
          sixCheck_03456
          sixCheck_03488)
        (sixRangeChecks_append 3520 32 32
          sixCheck_03520
          sixCheck_03552))))

private theorem sixCheck_03584 : sixRangeChecks 3584 32 := by
  decide +kernel

private theorem sixCheck_03616 : sixRangeChecks 3616 32 := by
  decide +kernel

private theorem sixCheck_03648 : sixRangeChecks 3648 32 := by
  decide +kernel

private theorem sixCheck_03680 : sixRangeChecks 3680 32 := by
  decide +kernel

private theorem sixCheck_03712 : sixRangeChecks 3712 32 := by
  decide +kernel

private theorem sixCheck_03744 : sixRangeChecks 3744 32 := by
  decide +kernel

private theorem sixCheck_03776 : sixRangeChecks 3776 32 := by
  decide +kernel

private theorem sixCheck_03808 : sixRangeChecks 3808 32 := by
  decide +kernel

private theorem sixCheck_03840 : sixRangeChecks 3840 32 := by
  decide +kernel

private theorem sixCheck_03872 : sixRangeChecks 3872 32 := by
  decide +kernel

private theorem sixCheck_03904 : sixRangeChecks 3904 32 := by
  decide +kernel

private theorem sixCheck_03936 : sixRangeChecks 3936 32 := by
  decide +kernel

private theorem sixCheck_03968 : sixRangeChecks 3968 32 := by
  decide +kernel

private theorem sixCheck_04000 : sixRangeChecks 4000 32 := by
  decide +kernel

private theorem sixCheck_04032 : sixRangeChecks 4032 32 := by
  decide +kernel

private theorem sixCheck_04064 : sixRangeChecks 4064 32 := by
  decide +kernel

private theorem sixGroup_03584 : sixRangeChecks 3584 512 :=
  (sixRangeChecks_append 3584 256 256
    (sixRangeChecks_append 3584 128 128
      (sixRangeChecks_append 3584 64 64
        (sixRangeChecks_append 3584 32 32
          sixCheck_03584
          sixCheck_03616)
        (sixRangeChecks_append 3648 32 32
          sixCheck_03648
          sixCheck_03680))
      (sixRangeChecks_append 3712 64 64
        (sixRangeChecks_append 3712 32 32
          sixCheck_03712
          sixCheck_03744)
        (sixRangeChecks_append 3776 32 32
          sixCheck_03776
          sixCheck_03808)))
    (sixRangeChecks_append 3840 128 128
      (sixRangeChecks_append 3840 64 64
        (sixRangeChecks_append 3840 32 32
          sixCheck_03840
          sixCheck_03872)
        (sixRangeChecks_append 3904 32 32
          sixCheck_03904
          sixCheck_03936))
      (sixRangeChecks_append 3968 64 64
        (sixRangeChecks_append 3968 32 32
          sixCheck_03968
          sixCheck_04000)
        (sixRangeChecks_append 4032 32 32
          sixCheck_04032
          sixCheck_04064))))

private theorem sixCheck_04096 : sixRangeChecks 4096 32 := by
  decide +kernel

private theorem sixCheck_04128 : sixRangeChecks 4128 32 := by
  decide +kernel

private theorem sixCheck_04160 : sixRangeChecks 4160 32 := by
  decide +kernel

private theorem sixCheck_04192 : sixRangeChecks 4192 32 := by
  decide +kernel

private theorem sixCheck_04224 : sixRangeChecks 4224 32 := by
  decide +kernel

private theorem sixCheck_04256 : sixRangeChecks 4256 32 := by
  decide +kernel

private theorem sixCheck_04288 : sixRangeChecks 4288 32 := by
  decide +kernel

private theorem sixCheck_04320 : sixRangeChecks 4320 32 := by
  decide +kernel

private theorem sixCheck_04352 : sixRangeChecks 4352 32 := by
  decide +kernel

private theorem sixCheck_04384 : sixRangeChecks 4384 32 := by
  decide +kernel

private theorem sixCheck_04416 : sixRangeChecks 4416 32 := by
  decide +kernel

private theorem sixCheck_04448 : sixRangeChecks 4448 32 := by
  decide +kernel

private theorem sixCheck_04480 : sixRangeChecks 4480 32 := by
  decide +kernel

private theorem sixCheck_04512 : sixRangeChecks 4512 32 := by
  decide +kernel

private theorem sixCheck_04544 : sixRangeChecks 4544 32 := by
  decide +kernel

private theorem sixCheck_04576 : sixRangeChecks 4576 32 := by
  decide +kernel

private theorem sixGroup_04096 : sixRangeChecks 4096 512 :=
  (sixRangeChecks_append 4096 256 256
    (sixRangeChecks_append 4096 128 128
      (sixRangeChecks_append 4096 64 64
        (sixRangeChecks_append 4096 32 32
          sixCheck_04096
          sixCheck_04128)
        (sixRangeChecks_append 4160 32 32
          sixCheck_04160
          sixCheck_04192))
      (sixRangeChecks_append 4224 64 64
        (sixRangeChecks_append 4224 32 32
          sixCheck_04224
          sixCheck_04256)
        (sixRangeChecks_append 4288 32 32
          sixCheck_04288
          sixCheck_04320)))
    (sixRangeChecks_append 4352 128 128
      (sixRangeChecks_append 4352 64 64
        (sixRangeChecks_append 4352 32 32
          sixCheck_04352
          sixCheck_04384)
        (sixRangeChecks_append 4416 32 32
          sixCheck_04416
          sixCheck_04448))
      (sixRangeChecks_append 4480 64 64
        (sixRangeChecks_append 4480 32 32
          sixCheck_04480
          sixCheck_04512)
        (sixRangeChecks_append 4544 32 32
          sixCheck_04544
          sixCheck_04576))))

private theorem sixCheck_04608 : sixRangeChecks 4608 32 := by
  decide +kernel

private theorem sixCheck_04640 : sixRangeChecks 4640 32 := by
  decide +kernel

private theorem sixCheck_04672 : sixRangeChecks 4672 32 := by
  decide +kernel

private theorem sixCheck_04704 : sixRangeChecks 4704 32 := by
  decide +kernel

private theorem sixCheck_04736 : sixRangeChecks 4736 32 := by
  decide +kernel

private theorem sixCheck_04768 : sixRangeChecks 4768 32 := by
  decide +kernel

private theorem sixCheck_04800 : sixRangeChecks 4800 32 := by
  decide +kernel

private theorem sixCheck_04832 : sixRangeChecks 4832 32 := by
  decide +kernel

private theorem sixCheck_04864 : sixRangeChecks 4864 32 := by
  decide +kernel

private theorem sixCheck_04896 : sixRangeChecks 4896 32 := by
  decide +kernel

private theorem sixCheck_04928 : sixRangeChecks 4928 32 := by
  decide +kernel

private theorem sixCheck_04960 : sixRangeChecks 4960 32 := by
  decide +kernel

private theorem sixCheck_04992 : sixRangeChecks 4992 32 := by
  decide +kernel

private theorem sixCheck_05024 : sixRangeChecks 5024 32 := by
  decide +kernel

private theorem sixCheck_05056 : sixRangeChecks 5056 32 := by
  decide +kernel

private theorem sixCheck_05088 : sixRangeChecks 5088 32 := by
  decide +kernel

private theorem sixGroup_04608 : sixRangeChecks 4608 512 :=
  (sixRangeChecks_append 4608 256 256
    (sixRangeChecks_append 4608 128 128
      (sixRangeChecks_append 4608 64 64
        (sixRangeChecks_append 4608 32 32
          sixCheck_04608
          sixCheck_04640)
        (sixRangeChecks_append 4672 32 32
          sixCheck_04672
          sixCheck_04704))
      (sixRangeChecks_append 4736 64 64
        (sixRangeChecks_append 4736 32 32
          sixCheck_04736
          sixCheck_04768)
        (sixRangeChecks_append 4800 32 32
          sixCheck_04800
          sixCheck_04832)))
    (sixRangeChecks_append 4864 128 128
      (sixRangeChecks_append 4864 64 64
        (sixRangeChecks_append 4864 32 32
          sixCheck_04864
          sixCheck_04896)
        (sixRangeChecks_append 4928 32 32
          sixCheck_04928
          sixCheck_04960))
      (sixRangeChecks_append 4992 64 64
        (sixRangeChecks_append 4992 32 32
          sixCheck_04992
          sixCheck_05024)
        (sixRangeChecks_append 5056 32 32
          sixCheck_05056
          sixCheck_05088))))

private theorem sixCheck_05120 : sixRangeChecks 5120 32 := by
  decide +kernel

private theorem sixCheck_05152 : sixRangeChecks 5152 32 := by
  decide +kernel

private theorem sixCheck_05184 : sixRangeChecks 5184 32 := by
  decide +kernel

private theorem sixCheck_05216 : sixRangeChecks 5216 32 := by
  decide +kernel

private theorem sixCheck_05248 : sixRangeChecks 5248 32 := by
  decide +kernel

private theorem sixCheck_05280 : sixRangeChecks 5280 32 := by
  decide +kernel

private theorem sixCheck_05312 : sixRangeChecks 5312 32 := by
  decide +kernel

private theorem sixCheck_05344 : sixRangeChecks 5344 32 := by
  decide +kernel

private theorem sixCheck_05376 : sixRangeChecks 5376 32 := by
  decide +kernel

private theorem sixCheck_05408 : sixRangeChecks 5408 32 := by
  decide +kernel

private theorem sixCheck_05440 : sixRangeChecks 5440 32 := by
  decide +kernel

private theorem sixCheck_05472 : sixRangeChecks 5472 32 := by
  decide +kernel

private theorem sixCheck_05504 : sixRangeChecks 5504 32 := by
  decide +kernel

private theorem sixCheck_05536 : sixRangeChecks 5536 32 := by
  decide +kernel

private theorem sixCheck_05568 : sixRangeChecks 5568 32 := by
  decide +kernel

private theorem sixCheck_05600 : sixRangeChecks 5600 32 := by
  decide +kernel

private theorem sixGroup_05120 : sixRangeChecks 5120 512 :=
  (sixRangeChecks_append 5120 256 256
    (sixRangeChecks_append 5120 128 128
      (sixRangeChecks_append 5120 64 64
        (sixRangeChecks_append 5120 32 32
          sixCheck_05120
          sixCheck_05152)
        (sixRangeChecks_append 5184 32 32
          sixCheck_05184
          sixCheck_05216))
      (sixRangeChecks_append 5248 64 64
        (sixRangeChecks_append 5248 32 32
          sixCheck_05248
          sixCheck_05280)
        (sixRangeChecks_append 5312 32 32
          sixCheck_05312
          sixCheck_05344)))
    (sixRangeChecks_append 5376 128 128
      (sixRangeChecks_append 5376 64 64
        (sixRangeChecks_append 5376 32 32
          sixCheck_05376
          sixCheck_05408)
        (sixRangeChecks_append 5440 32 32
          sixCheck_05440
          sixCheck_05472))
      (sixRangeChecks_append 5504 64 64
        (sixRangeChecks_append 5504 32 32
          sixCheck_05504
          sixCheck_05536)
        (sixRangeChecks_append 5568 32 32
          sixCheck_05568
          sixCheck_05600))))

private theorem sixCheck_05632 : sixRangeChecks 5632 32 := by
  decide +kernel

private theorem sixCheck_05664 : sixRangeChecks 5664 32 := by
  decide +kernel

private theorem sixCheck_05696 : sixRangeChecks 5696 32 := by
  decide +kernel

private theorem sixCheck_05728 : sixRangeChecks 5728 32 := by
  decide +kernel

private theorem sixCheck_05760 : sixRangeChecks 5760 32 := by
  decide +kernel

private theorem sixCheck_05792 : sixRangeChecks 5792 32 := by
  decide +kernel

private theorem sixCheck_05824 : sixRangeChecks 5824 32 := by
  decide +kernel

private theorem sixCheck_05856 : sixRangeChecks 5856 32 := by
  decide +kernel

private theorem sixCheck_05888 : sixRangeChecks 5888 32 := by
  decide +kernel

private theorem sixCheck_05920 : sixRangeChecks 5920 32 := by
  decide +kernel

private theorem sixCheck_05952 : sixRangeChecks 5952 32 := by
  decide +kernel

private theorem sixCheck_05984 : sixRangeChecks 5984 32 := by
  decide +kernel

private theorem sixCheck_06016 : sixRangeChecks 6016 32 := by
  decide +kernel

private theorem sixCheck_06048 : sixRangeChecks 6048 32 := by
  decide +kernel

private theorem sixCheck_06080 : sixRangeChecks 6080 32 := by
  decide +kernel

private theorem sixCheck_06112 : sixRangeChecks 6112 32 := by
  decide +kernel

private theorem sixGroup_05632 : sixRangeChecks 5632 512 :=
  (sixRangeChecks_append 5632 256 256
    (sixRangeChecks_append 5632 128 128
      (sixRangeChecks_append 5632 64 64
        (sixRangeChecks_append 5632 32 32
          sixCheck_05632
          sixCheck_05664)
        (sixRangeChecks_append 5696 32 32
          sixCheck_05696
          sixCheck_05728))
      (sixRangeChecks_append 5760 64 64
        (sixRangeChecks_append 5760 32 32
          sixCheck_05760
          sixCheck_05792)
        (sixRangeChecks_append 5824 32 32
          sixCheck_05824
          sixCheck_05856)))
    (sixRangeChecks_append 5888 128 128
      (sixRangeChecks_append 5888 64 64
        (sixRangeChecks_append 5888 32 32
          sixCheck_05888
          sixCheck_05920)
        (sixRangeChecks_append 5952 32 32
          sixCheck_05952
          sixCheck_05984))
      (sixRangeChecks_append 6016 64 64
        (sixRangeChecks_append 6016 32 32
          sixCheck_06016
          sixCheck_06048)
        (sixRangeChecks_append 6080 32 32
          sixCheck_06080
          sixCheck_06112))))

private theorem sixCheck_06144 : sixRangeChecks 6144 32 := by
  decide +kernel

private theorem sixCheck_06176 : sixRangeChecks 6176 32 := by
  decide +kernel

private theorem sixCheck_06208 : sixRangeChecks 6208 32 := by
  decide +kernel

private theorem sixCheck_06240 : sixRangeChecks 6240 32 := by
  decide +kernel

private theorem sixCheck_06272 : sixRangeChecks 6272 32 := by
  decide +kernel

private theorem sixCheck_06304 : sixRangeChecks 6304 32 := by
  decide +kernel

private theorem sixCheck_06336 : sixRangeChecks 6336 32 := by
  decide +kernel

private theorem sixCheck_06368 : sixRangeChecks 6368 32 := by
  decide +kernel

private theorem sixCheck_06400 : sixRangeChecks 6400 32 := by
  decide +kernel

private theorem sixCheck_06432 : sixRangeChecks 6432 32 := by
  decide +kernel

private theorem sixCheck_06464 : sixRangeChecks 6464 32 := by
  decide +kernel

private theorem sixCheck_06496 : sixRangeChecks 6496 32 := by
  decide +kernel

private theorem sixCheck_06528 : sixRangeChecks 6528 32 := by
  decide +kernel

private theorem sixCheck_06560 : sixRangeChecks 6560 32 := by
  decide +kernel

private theorem sixCheck_06592 : sixRangeChecks 6592 32 := by
  decide +kernel

private theorem sixCheck_06624 : sixRangeChecks 6624 32 := by
  decide +kernel

private theorem sixGroup_06144 : sixRangeChecks 6144 512 :=
  (sixRangeChecks_append 6144 256 256
    (sixRangeChecks_append 6144 128 128
      (sixRangeChecks_append 6144 64 64
        (sixRangeChecks_append 6144 32 32
          sixCheck_06144
          sixCheck_06176)
        (sixRangeChecks_append 6208 32 32
          sixCheck_06208
          sixCheck_06240))
      (sixRangeChecks_append 6272 64 64
        (sixRangeChecks_append 6272 32 32
          sixCheck_06272
          sixCheck_06304)
        (sixRangeChecks_append 6336 32 32
          sixCheck_06336
          sixCheck_06368)))
    (sixRangeChecks_append 6400 128 128
      (sixRangeChecks_append 6400 64 64
        (sixRangeChecks_append 6400 32 32
          sixCheck_06400
          sixCheck_06432)
        (sixRangeChecks_append 6464 32 32
          sixCheck_06464
          sixCheck_06496))
      (sixRangeChecks_append 6528 64 64
        (sixRangeChecks_append 6528 32 32
          sixCheck_06528
          sixCheck_06560)
        (sixRangeChecks_append 6592 32 32
          sixCheck_06592
          sixCheck_06624))))

private theorem sixCheck_06656 : sixRangeChecks 6656 32 := by
  decide +kernel

private theorem sixCheck_06688 : sixRangeChecks 6688 32 := by
  decide +kernel

private theorem sixCheck_06720 : sixRangeChecks 6720 32 := by
  decide +kernel

private theorem sixCheck_06752 : sixRangeChecks 6752 32 := by
  decide +kernel

private theorem sixCheck_06784 : sixRangeChecks 6784 32 := by
  decide +kernel

private theorem sixCheck_06816 : sixRangeChecks 6816 32 := by
  decide +kernel

private theorem sixCheck_06848 : sixRangeChecks 6848 32 := by
  decide +kernel

private theorem sixCheck_06880 : sixRangeChecks 6880 32 := by
  decide +kernel

private theorem sixCheck_06912 : sixRangeChecks 6912 32 := by
  decide +kernel

private theorem sixCheck_06944 : sixRangeChecks 6944 32 := by
  decide +kernel

private theorem sixCheck_06976 : sixRangeChecks 6976 32 := by
  decide +kernel

private theorem sixCheck_07008 : sixRangeChecks 7008 32 := by
  decide +kernel

private theorem sixCheck_07040 : sixRangeChecks 7040 32 := by
  decide +kernel

private theorem sixCheck_07072 : sixRangeChecks 7072 32 := by
  decide +kernel

private theorem sixCheck_07104 : sixRangeChecks 7104 32 := by
  decide +kernel

private theorem sixCheck_07136 : sixRangeChecks 7136 32 := by
  decide +kernel

private theorem sixGroup_06656 : sixRangeChecks 6656 512 :=
  (sixRangeChecks_append 6656 256 256
    (sixRangeChecks_append 6656 128 128
      (sixRangeChecks_append 6656 64 64
        (sixRangeChecks_append 6656 32 32
          sixCheck_06656
          sixCheck_06688)
        (sixRangeChecks_append 6720 32 32
          sixCheck_06720
          sixCheck_06752))
      (sixRangeChecks_append 6784 64 64
        (sixRangeChecks_append 6784 32 32
          sixCheck_06784
          sixCheck_06816)
        (sixRangeChecks_append 6848 32 32
          sixCheck_06848
          sixCheck_06880)))
    (sixRangeChecks_append 6912 128 128
      (sixRangeChecks_append 6912 64 64
        (sixRangeChecks_append 6912 32 32
          sixCheck_06912
          sixCheck_06944)
        (sixRangeChecks_append 6976 32 32
          sixCheck_06976
          sixCheck_07008))
      (sixRangeChecks_append 7040 64 64
        (sixRangeChecks_append 7040 32 32
          sixCheck_07040
          sixCheck_07072)
        (sixRangeChecks_append 7104 32 32
          sixCheck_07104
          sixCheck_07136))))

private theorem sixCheck_07168 : sixRangeChecks 7168 32 := by
  decide +kernel

private theorem sixCheck_07200 : sixRangeChecks 7200 32 := by
  decide +kernel

private theorem sixCheck_07232 : sixRangeChecks 7232 32 := by
  decide +kernel

private theorem sixCheck_07264 : sixRangeChecks 7264 32 := by
  decide +kernel

private theorem sixCheck_07296 : sixRangeChecks 7296 32 := by
  decide +kernel

private theorem sixCheck_07328 : sixRangeChecks 7328 32 := by
  decide +kernel

private theorem sixCheck_07360 : sixRangeChecks 7360 32 := by
  decide +kernel

private theorem sixCheck_07392 : sixRangeChecks 7392 32 := by
  decide +kernel

private theorem sixCheck_07424 : sixRangeChecks 7424 32 := by
  decide +kernel

private theorem sixCheck_07456 : sixRangeChecks 7456 32 := by
  decide +kernel

private theorem sixCheck_07488 : sixRangeChecks 7488 32 := by
  decide +kernel

private theorem sixCheck_07520 : sixRangeChecks 7520 32 := by
  decide +kernel

private theorem sixCheck_07552 : sixRangeChecks 7552 32 := by
  decide +kernel

private theorem sixCheck_07584 : sixRangeChecks 7584 32 := by
  decide +kernel

private theorem sixCheck_07616 : sixRangeChecks 7616 32 := by
  decide +kernel

private theorem sixCheck_07648 : sixRangeChecks 7648 32 := by
  decide +kernel

private theorem sixGroup_07168 : sixRangeChecks 7168 512 :=
  (sixRangeChecks_append 7168 256 256
    (sixRangeChecks_append 7168 128 128
      (sixRangeChecks_append 7168 64 64
        (sixRangeChecks_append 7168 32 32
          sixCheck_07168
          sixCheck_07200)
        (sixRangeChecks_append 7232 32 32
          sixCheck_07232
          sixCheck_07264))
      (sixRangeChecks_append 7296 64 64
        (sixRangeChecks_append 7296 32 32
          sixCheck_07296
          sixCheck_07328)
        (sixRangeChecks_append 7360 32 32
          sixCheck_07360
          sixCheck_07392)))
    (sixRangeChecks_append 7424 128 128
      (sixRangeChecks_append 7424 64 64
        (sixRangeChecks_append 7424 32 32
          sixCheck_07424
          sixCheck_07456)
        (sixRangeChecks_append 7488 32 32
          sixCheck_07488
          sixCheck_07520))
      (sixRangeChecks_append 7552 64 64
        (sixRangeChecks_append 7552 32 32
          sixCheck_07552
          sixCheck_07584)
        (sixRangeChecks_append 7616 32 32
          sixCheck_07616
          sixCheck_07648))))

private theorem sixCheck_07680 : sixRangeChecks 7680 32 := by
  decide +kernel

private theorem sixCheck_07712 : sixRangeChecks 7712 32 := by
  decide +kernel

private theorem sixCheck_07744 : sixRangeChecks 7744 32 := by
  decide +kernel

private theorem sixCheck_07776 : sixRangeChecks 7776 32 := by
  decide +kernel

private theorem sixCheck_07808 : sixRangeChecks 7808 32 := by
  decide +kernel

private theorem sixCheck_07840 : sixRangeChecks 7840 32 := by
  decide +kernel

private theorem sixCheck_07872 : sixRangeChecks 7872 32 := by
  decide +kernel

private theorem sixCheck_07904 : sixRangeChecks 7904 32 := by
  decide +kernel

private theorem sixCheck_07936 : sixRangeChecks 7936 32 := by
  decide +kernel

private theorem sixCheck_07968 : sixRangeChecks 7968 32 := by
  decide +kernel

private theorem sixCheck_08000 : sixRangeChecks 8000 32 := by
  decide +kernel

private theorem sixCheck_08032 : sixRangeChecks 8032 32 := by
  decide +kernel

private theorem sixCheck_08064 : sixRangeChecks 8064 32 := by
  decide +kernel

private theorem sixCheck_08096 : sixRangeChecks 8096 32 := by
  decide +kernel

private theorem sixCheck_08128 : sixRangeChecks 8128 32 := by
  decide +kernel

private theorem sixCheck_08160 : sixRangeChecks 8160 32 := by
  decide +kernel

private theorem sixGroup_07680 : sixRangeChecks 7680 512 :=
  (sixRangeChecks_append 7680 256 256
    (sixRangeChecks_append 7680 128 128
      (sixRangeChecks_append 7680 64 64
        (sixRangeChecks_append 7680 32 32
          sixCheck_07680
          sixCheck_07712)
        (sixRangeChecks_append 7744 32 32
          sixCheck_07744
          sixCheck_07776))
      (sixRangeChecks_append 7808 64 64
        (sixRangeChecks_append 7808 32 32
          sixCheck_07808
          sixCheck_07840)
        (sixRangeChecks_append 7872 32 32
          sixCheck_07872
          sixCheck_07904)))
    (sixRangeChecks_append 7936 128 128
      (sixRangeChecks_append 7936 64 64
        (sixRangeChecks_append 7936 32 32
          sixCheck_07936
          sixCheck_07968)
        (sixRangeChecks_append 8000 32 32
          sixCheck_08000
          sixCheck_08032))
      (sixRangeChecks_append 8064 64 64
        (sixRangeChecks_append 8064 32 32
          sixCheck_08064
          sixCheck_08096)
        (sixRangeChecks_append 8128 32 32
          sixCheck_08128
          sixCheck_08160))))

private theorem sixCheck_08192 : sixRangeChecks 8192 32 := by
  decide +kernel

private theorem sixCheck_08224 : sixRangeChecks 8224 32 := by
  decide +kernel

private theorem sixCheck_08256 : sixRangeChecks 8256 32 := by
  decide +kernel

private theorem sixCheck_08288 : sixRangeChecks 8288 32 := by
  decide +kernel

private theorem sixCheck_08320 : sixRangeChecks 8320 32 := by
  decide +kernel

private theorem sixCheck_08352 : sixRangeChecks 8352 32 := by
  decide +kernel

private theorem sixCheck_08384 : sixRangeChecks 8384 32 := by
  decide +kernel

private theorem sixCheck_08416 : sixRangeChecks 8416 32 := by
  decide +kernel

private theorem sixCheck_08448 : sixRangeChecks 8448 32 := by
  decide +kernel

private theorem sixCheck_08480 : sixRangeChecks 8480 32 := by
  decide +kernel

private theorem sixCheck_08512 : sixRangeChecks 8512 32 := by
  decide +kernel

private theorem sixCheck_08544 : sixRangeChecks 8544 32 := by
  decide +kernel

private theorem sixCheck_08576 : sixRangeChecks 8576 32 := by
  decide +kernel

private theorem sixCheck_08608 : sixRangeChecks 8608 32 := by
  decide +kernel

private theorem sixCheck_08640 : sixRangeChecks 8640 32 := by
  decide +kernel

private theorem sixCheck_08672 : sixRangeChecks 8672 32 := by
  decide +kernel

private theorem sixGroup_08192 : sixRangeChecks 8192 512 :=
  (sixRangeChecks_append 8192 256 256
    (sixRangeChecks_append 8192 128 128
      (sixRangeChecks_append 8192 64 64
        (sixRangeChecks_append 8192 32 32
          sixCheck_08192
          sixCheck_08224)
        (sixRangeChecks_append 8256 32 32
          sixCheck_08256
          sixCheck_08288))
      (sixRangeChecks_append 8320 64 64
        (sixRangeChecks_append 8320 32 32
          sixCheck_08320
          sixCheck_08352)
        (sixRangeChecks_append 8384 32 32
          sixCheck_08384
          sixCheck_08416)))
    (sixRangeChecks_append 8448 128 128
      (sixRangeChecks_append 8448 64 64
        (sixRangeChecks_append 8448 32 32
          sixCheck_08448
          sixCheck_08480)
        (sixRangeChecks_append 8512 32 32
          sixCheck_08512
          sixCheck_08544))
      (sixRangeChecks_append 8576 64 64
        (sixRangeChecks_append 8576 32 32
          sixCheck_08576
          sixCheck_08608)
        (sixRangeChecks_append 8640 32 32
          sixCheck_08640
          sixCheck_08672))))

private theorem sixCheck_08704 : sixRangeChecks 8704 32 := by
  decide +kernel

private theorem sixCheck_08736 : sixRangeChecks 8736 32 := by
  decide +kernel

private theorem sixCheck_08768 : sixRangeChecks 8768 32 := by
  decide +kernel

private theorem sixCheck_08800 : sixRangeChecks 8800 32 := by
  decide +kernel

private theorem sixCheck_08832 : sixRangeChecks 8832 32 := by
  decide +kernel

private theorem sixCheck_08864 : sixRangeChecks 8864 32 := by
  decide +kernel

private theorem sixCheck_08896 : sixRangeChecks 8896 32 := by
  decide +kernel

private theorem sixCheck_08928 : sixRangeChecks 8928 32 := by
  decide +kernel

private theorem sixCheck_08960 : sixRangeChecks 8960 32 := by
  decide +kernel

private theorem sixCheck_08992 : sixRangeChecks 8992 32 := by
  decide +kernel

private theorem sixCheck_09024 : sixRangeChecks 9024 32 := by
  decide +kernel

private theorem sixCheck_09056 : sixRangeChecks 9056 32 := by
  decide +kernel

private theorem sixCheck_09088 : sixRangeChecks 9088 32 := by
  decide +kernel

private theorem sixCheck_09120 : sixRangeChecks 9120 32 := by
  decide +kernel

private theorem sixCheck_09152 : sixRangeChecks 9152 32 := by
  decide +kernel

private theorem sixCheck_09184 : sixRangeChecks 9184 32 := by
  decide +kernel

private theorem sixGroup_08704 : sixRangeChecks 8704 512 :=
  (sixRangeChecks_append 8704 256 256
    (sixRangeChecks_append 8704 128 128
      (sixRangeChecks_append 8704 64 64
        (sixRangeChecks_append 8704 32 32
          sixCheck_08704
          sixCheck_08736)
        (sixRangeChecks_append 8768 32 32
          sixCheck_08768
          sixCheck_08800))
      (sixRangeChecks_append 8832 64 64
        (sixRangeChecks_append 8832 32 32
          sixCheck_08832
          sixCheck_08864)
        (sixRangeChecks_append 8896 32 32
          sixCheck_08896
          sixCheck_08928)))
    (sixRangeChecks_append 8960 128 128
      (sixRangeChecks_append 8960 64 64
        (sixRangeChecks_append 8960 32 32
          sixCheck_08960
          sixCheck_08992)
        (sixRangeChecks_append 9024 32 32
          sixCheck_09024
          sixCheck_09056))
      (sixRangeChecks_append 9088 64 64
        (sixRangeChecks_append 9088 32 32
          sixCheck_09088
          sixCheck_09120)
        (sixRangeChecks_append 9152 32 32
          sixCheck_09152
          sixCheck_09184))))

private theorem sixCheck_09216 : sixRangeChecks 9216 32 := by
  decide +kernel

private theorem sixCheck_09248 : sixRangeChecks 9248 32 := by
  decide +kernel

private theorem sixCheck_09280 : sixRangeChecks 9280 32 := by
  decide +kernel

private theorem sixCheck_09312 : sixRangeChecks 9312 32 := by
  decide +kernel

private theorem sixCheck_09344 : sixRangeChecks 9344 32 := by
  decide +kernel

private theorem sixCheck_09376 : sixRangeChecks 9376 32 := by
  decide +kernel

private theorem sixCheck_09408 : sixRangeChecks 9408 32 := by
  decide +kernel

private theorem sixCheck_09440 : sixRangeChecks 9440 32 := by
  decide +kernel

private theorem sixCheck_09472 : sixRangeChecks 9472 32 := by
  decide +kernel

private theorem sixCheck_09504 : sixRangeChecks 9504 32 := by
  decide +kernel

private theorem sixCheck_09536 : sixRangeChecks 9536 32 := by
  decide +kernel

private theorem sixCheck_09568 : sixRangeChecks 9568 32 := by
  decide +kernel

private theorem sixCheck_09600 : sixRangeChecks 9600 32 := by
  decide +kernel

private theorem sixCheck_09632 : sixRangeChecks 9632 32 := by
  decide +kernel

private theorem sixCheck_09664 : sixRangeChecks 9664 32 := by
  decide +kernel

private theorem sixCheck_09696 : sixRangeChecks 9696 32 := by
  decide +kernel

private theorem sixGroup_09216 : sixRangeChecks 9216 512 :=
  (sixRangeChecks_append 9216 256 256
    (sixRangeChecks_append 9216 128 128
      (sixRangeChecks_append 9216 64 64
        (sixRangeChecks_append 9216 32 32
          sixCheck_09216
          sixCheck_09248)
        (sixRangeChecks_append 9280 32 32
          sixCheck_09280
          sixCheck_09312))
      (sixRangeChecks_append 9344 64 64
        (sixRangeChecks_append 9344 32 32
          sixCheck_09344
          sixCheck_09376)
        (sixRangeChecks_append 9408 32 32
          sixCheck_09408
          sixCheck_09440)))
    (sixRangeChecks_append 9472 128 128
      (sixRangeChecks_append 9472 64 64
        (sixRangeChecks_append 9472 32 32
          sixCheck_09472
          sixCheck_09504)
        (sixRangeChecks_append 9536 32 32
          sixCheck_09536
          sixCheck_09568))
      (sixRangeChecks_append 9600 64 64
        (sixRangeChecks_append 9600 32 32
          sixCheck_09600
          sixCheck_09632)
        (sixRangeChecks_append 9664 32 32
          sixCheck_09664
          sixCheck_09696))))

private theorem sixCheck_09728 : sixRangeChecks 9728 32 := by
  decide +kernel

private theorem sixCheck_09760 : sixRangeChecks 9760 32 := by
  decide +kernel

private theorem sixCheck_09792 : sixRangeChecks 9792 32 := by
  decide +kernel

private theorem sixCheck_09824 : sixRangeChecks 9824 32 := by
  decide +kernel

private theorem sixCheck_09856 : sixRangeChecks 9856 32 := by
  decide +kernel

private theorem sixCheck_09888 : sixRangeChecks 9888 32 := by
  decide +kernel

private theorem sixCheck_09920 : sixRangeChecks 9920 32 := by
  decide +kernel

private theorem sixCheck_09952 : sixRangeChecks 9952 32 := by
  decide +kernel

private theorem sixCheck_09984 : sixRangeChecks 9984 32 := by
  decide +kernel

private theorem sixCheck_10016 : sixRangeChecks 10016 32 := by
  decide +kernel

private theorem sixCheck_10048 : sixRangeChecks 10048 32 := by
  decide +kernel

private theorem sixCheck_10080 : sixRangeChecks 10080 32 := by
  decide +kernel

private theorem sixCheck_10112 : sixRangeChecks 10112 32 := by
  decide +kernel

private theorem sixCheck_10144 : sixRangeChecks 10144 32 := by
  decide +kernel

private theorem sixCheck_10176 : sixRangeChecks 10176 32 := by
  decide +kernel

private theorem sixCheck_10208 : sixRangeChecks 10208 32 := by
  decide +kernel

private theorem sixGroup_09728 : sixRangeChecks 9728 512 :=
  (sixRangeChecks_append 9728 256 256
    (sixRangeChecks_append 9728 128 128
      (sixRangeChecks_append 9728 64 64
        (sixRangeChecks_append 9728 32 32
          sixCheck_09728
          sixCheck_09760)
        (sixRangeChecks_append 9792 32 32
          sixCheck_09792
          sixCheck_09824))
      (sixRangeChecks_append 9856 64 64
        (sixRangeChecks_append 9856 32 32
          sixCheck_09856
          sixCheck_09888)
        (sixRangeChecks_append 9920 32 32
          sixCheck_09920
          sixCheck_09952)))
    (sixRangeChecks_append 9984 128 128
      (sixRangeChecks_append 9984 64 64
        (sixRangeChecks_append 9984 32 32
          sixCheck_09984
          sixCheck_10016)
        (sixRangeChecks_append 10048 32 32
          sixCheck_10048
          sixCheck_10080))
      (sixRangeChecks_append 10112 64 64
        (sixRangeChecks_append 10112 32 32
          sixCheck_10112
          sixCheck_10144)
        (sixRangeChecks_append 10176 32 32
          sixCheck_10176
          sixCheck_10208))))

private theorem sixCheck_10240 : sixRangeChecks 10240 32 := by
  decide +kernel

private theorem sixCheck_10272 : sixRangeChecks 10272 32 := by
  decide +kernel

private theorem sixCheck_10304 : sixRangeChecks 10304 32 := by
  decide +kernel

private theorem sixCheck_10336 : sixRangeChecks 10336 32 := by
  decide +kernel

private theorem sixCheck_10368 : sixRangeChecks 10368 32 := by
  decide +kernel

private theorem sixCheck_10400 : sixRangeChecks 10400 32 := by
  decide +kernel

private theorem sixCheck_10432 : sixRangeChecks 10432 32 := by
  decide +kernel

private theorem sixCheck_10464 : sixRangeChecks 10464 32 := by
  decide +kernel

private theorem sixCheck_10496 : sixRangeChecks 10496 32 := by
  decide +kernel

private theorem sixCheck_10528 : sixRangeChecks 10528 32 := by
  decide +kernel

private theorem sixCheck_10560 : sixRangeChecks 10560 32 := by
  decide +kernel

private theorem sixCheck_10592 : sixRangeChecks 10592 32 := by
  decide +kernel

private theorem sixCheck_10624 : sixRangeChecks 10624 32 := by
  decide +kernel

private theorem sixCheck_10656 : sixRangeChecks 10656 32 := by
  decide +kernel

private theorem sixCheck_10688 : sixRangeChecks 10688 32 := by
  decide +kernel

private theorem sixCheck_10720 : sixRangeChecks 10720 32 := by
  decide +kernel

private theorem sixGroup_10240 : sixRangeChecks 10240 512 :=
  (sixRangeChecks_append 10240 256 256
    (sixRangeChecks_append 10240 128 128
      (sixRangeChecks_append 10240 64 64
        (sixRangeChecks_append 10240 32 32
          sixCheck_10240
          sixCheck_10272)
        (sixRangeChecks_append 10304 32 32
          sixCheck_10304
          sixCheck_10336))
      (sixRangeChecks_append 10368 64 64
        (sixRangeChecks_append 10368 32 32
          sixCheck_10368
          sixCheck_10400)
        (sixRangeChecks_append 10432 32 32
          sixCheck_10432
          sixCheck_10464)))
    (sixRangeChecks_append 10496 128 128
      (sixRangeChecks_append 10496 64 64
        (sixRangeChecks_append 10496 32 32
          sixCheck_10496
          sixCheck_10528)
        (sixRangeChecks_append 10560 32 32
          sixCheck_10560
          sixCheck_10592))
      (sixRangeChecks_append 10624 64 64
        (sixRangeChecks_append 10624 32 32
          sixCheck_10624
          sixCheck_10656)
        (sixRangeChecks_append 10688 32 32
          sixCheck_10688
          sixCheck_10720))))

private theorem sixCheck_10752 : sixRangeChecks 10752 32 := by
  decide +kernel

private theorem sixCheck_10784 : sixRangeChecks 10784 32 := by
  decide +kernel

private theorem sixCheck_10816 : sixRangeChecks 10816 32 := by
  decide +kernel

private theorem sixCheck_10848 : sixRangeChecks 10848 32 := by
  decide +kernel

private theorem sixCheck_10880 : sixRangeChecks 10880 32 := by
  decide +kernel

private theorem sixCheck_10912 : sixRangeChecks 10912 32 := by
  decide +kernel

private theorem sixCheck_10944 : sixRangeChecks 10944 32 := by
  decide +kernel

private theorem sixCheck_10976 : sixRangeChecks 10976 32 := by
  decide +kernel

private theorem sixCheck_11008 : sixRangeChecks 11008 32 := by
  decide +kernel

private theorem sixCheck_11040 : sixRangeChecks 11040 32 := by
  decide +kernel

private theorem sixCheck_11072 : sixRangeChecks 11072 32 := by
  decide +kernel

private theorem sixCheck_11104 : sixRangeChecks 11104 32 := by
  decide +kernel

private theorem sixCheck_11136 : sixRangeChecks 11136 32 := by
  decide +kernel

private theorem sixCheck_11168 : sixRangeChecks 11168 32 := by
  decide +kernel

private theorem sixCheck_11200 : sixRangeChecks 11200 32 := by
  decide +kernel

private theorem sixCheck_11232 : sixRangeChecks 11232 32 := by
  decide +kernel

private theorem sixGroup_10752 : sixRangeChecks 10752 512 :=
  (sixRangeChecks_append 10752 256 256
    (sixRangeChecks_append 10752 128 128
      (sixRangeChecks_append 10752 64 64
        (sixRangeChecks_append 10752 32 32
          sixCheck_10752
          sixCheck_10784)
        (sixRangeChecks_append 10816 32 32
          sixCheck_10816
          sixCheck_10848))
      (sixRangeChecks_append 10880 64 64
        (sixRangeChecks_append 10880 32 32
          sixCheck_10880
          sixCheck_10912)
        (sixRangeChecks_append 10944 32 32
          sixCheck_10944
          sixCheck_10976)))
    (sixRangeChecks_append 11008 128 128
      (sixRangeChecks_append 11008 64 64
        (sixRangeChecks_append 11008 32 32
          sixCheck_11008
          sixCheck_11040)
        (sixRangeChecks_append 11072 32 32
          sixCheck_11072
          sixCheck_11104))
      (sixRangeChecks_append 11136 64 64
        (sixRangeChecks_append 11136 32 32
          sixCheck_11136
          sixCheck_11168)
        (sixRangeChecks_append 11200 32 32
          sixCheck_11200
          sixCheck_11232))))

private theorem sixCheck_11264 : sixRangeChecks 11264 32 := by
  decide +kernel

private theorem sixCheck_11296 : sixRangeChecks 11296 32 := by
  decide +kernel

private theorem sixCheck_11328 : sixRangeChecks 11328 32 := by
  decide +kernel

private theorem sixCheck_11360 : sixRangeChecks 11360 32 := by
  decide +kernel

private theorem sixCheck_11392 : sixRangeChecks 11392 32 := by
  decide +kernel

private theorem sixCheck_11424 : sixRangeChecks 11424 32 := by
  decide +kernel

private theorem sixCheck_11456 : sixRangeChecks 11456 32 := by
  decide +kernel

private theorem sixCheck_11488 : sixRangeChecks 11488 32 := by
  decide +kernel

private theorem sixCheck_11520 : sixRangeChecks 11520 32 := by
  decide +kernel

private theorem sixCheck_11552 : sixRangeChecks 11552 32 := by
  decide +kernel

private theorem sixCheck_11584 : sixRangeChecks 11584 32 := by
  decide +kernel

private theorem sixCheck_11616 : sixRangeChecks 11616 32 := by
  decide +kernel

private theorem sixCheck_11648 : sixRangeChecks 11648 32 := by
  decide +kernel

private theorem sixCheck_11680 : sixRangeChecks 11680 32 := by
  decide +kernel

private theorem sixCheck_11712 : sixRangeChecks 11712 32 := by
  decide +kernel

private theorem sixCheck_11744 : sixRangeChecks 11744 32 := by
  decide +kernel

private theorem sixGroup_11264 : sixRangeChecks 11264 512 :=
  (sixRangeChecks_append 11264 256 256
    (sixRangeChecks_append 11264 128 128
      (sixRangeChecks_append 11264 64 64
        (sixRangeChecks_append 11264 32 32
          sixCheck_11264
          sixCheck_11296)
        (sixRangeChecks_append 11328 32 32
          sixCheck_11328
          sixCheck_11360))
      (sixRangeChecks_append 11392 64 64
        (sixRangeChecks_append 11392 32 32
          sixCheck_11392
          sixCheck_11424)
        (sixRangeChecks_append 11456 32 32
          sixCheck_11456
          sixCheck_11488)))
    (sixRangeChecks_append 11520 128 128
      (sixRangeChecks_append 11520 64 64
        (sixRangeChecks_append 11520 32 32
          sixCheck_11520
          sixCheck_11552)
        (sixRangeChecks_append 11584 32 32
          sixCheck_11584
          sixCheck_11616))
      (sixRangeChecks_append 11648 64 64
        (sixRangeChecks_append 11648 32 32
          sixCheck_11648
          sixCheck_11680)
        (sixRangeChecks_append 11712 32 32
          sixCheck_11712
          sixCheck_11744))))

private theorem sixCheck_11776 : sixRangeChecks 11776 32 := by
  decide +kernel

private theorem sixCheck_11808 : sixRangeChecks 11808 32 := by
  decide +kernel

private theorem sixCheck_11840 : sixRangeChecks 11840 32 := by
  decide +kernel

private theorem sixCheck_11872 : sixRangeChecks 11872 32 := by
  decide +kernel

private theorem sixCheck_11904 : sixRangeChecks 11904 32 := by
  decide +kernel

private theorem sixCheck_11936 : sixRangeChecks 11936 32 := by
  decide +kernel

private theorem sixCheck_11968 : sixRangeChecks 11968 32 := by
  decide +kernel

private theorem sixCheck_12000 : sixRangeChecks 12000 32 := by
  decide +kernel

private theorem sixCheck_12032 : sixRangeChecks 12032 32 := by
  decide +kernel

private theorem sixCheck_12064 : sixRangeChecks 12064 32 := by
  decide +kernel

private theorem sixCheck_12096 : sixRangeChecks 12096 32 := by
  decide +kernel

private theorem sixCheck_12128 : sixRangeChecks 12128 32 := by
  decide +kernel

private theorem sixCheck_12160 : sixRangeChecks 12160 32 := by
  decide +kernel

private theorem sixCheck_12192 : sixRangeChecks 12192 32 := by
  decide +kernel

private theorem sixCheck_12224 : sixRangeChecks 12224 32 := by
  decide +kernel

private theorem sixCheck_12256 : sixRangeChecks 12256 32 := by
  decide +kernel

private theorem sixGroup_11776 : sixRangeChecks 11776 512 :=
  (sixRangeChecks_append 11776 256 256
    (sixRangeChecks_append 11776 128 128
      (sixRangeChecks_append 11776 64 64
        (sixRangeChecks_append 11776 32 32
          sixCheck_11776
          sixCheck_11808)
        (sixRangeChecks_append 11840 32 32
          sixCheck_11840
          sixCheck_11872))
      (sixRangeChecks_append 11904 64 64
        (sixRangeChecks_append 11904 32 32
          sixCheck_11904
          sixCheck_11936)
        (sixRangeChecks_append 11968 32 32
          sixCheck_11968
          sixCheck_12000)))
    (sixRangeChecks_append 12032 128 128
      (sixRangeChecks_append 12032 64 64
        (sixRangeChecks_append 12032 32 32
          sixCheck_12032
          sixCheck_12064)
        (sixRangeChecks_append 12096 32 32
          sixCheck_12096
          sixCheck_12128))
      (sixRangeChecks_append 12160 64 64
        (sixRangeChecks_append 12160 32 32
          sixCheck_12160
          sixCheck_12192)
        (sixRangeChecks_append 12224 32 32
          sixCheck_12224
          sixCheck_12256))))

private theorem sixCheck_12288 : sixRangeChecks 12288 32 := by
  decide +kernel

private theorem sixCheck_12320 : sixRangeChecks 12320 32 := by
  decide +kernel

private theorem sixCheck_12352 : sixRangeChecks 12352 32 := by
  decide +kernel

private theorem sixCheck_12384 : sixRangeChecks 12384 32 := by
  decide +kernel

private theorem sixCheck_12416 : sixRangeChecks 12416 32 := by
  decide +kernel

private theorem sixCheck_12448 : sixRangeChecks 12448 32 := by
  decide +kernel

private theorem sixCheck_12480 : sixRangeChecks 12480 32 := by
  decide +kernel

private theorem sixCheck_12512 : sixRangeChecks 12512 32 := by
  decide +kernel

private theorem sixCheck_12544 : sixRangeChecks 12544 32 := by
  decide +kernel

private theorem sixCheck_12576 : sixRangeChecks 12576 32 := by
  decide +kernel

private theorem sixCheck_12608 : sixRangeChecks 12608 32 := by
  decide +kernel

private theorem sixCheck_12640 : sixRangeChecks 12640 32 := by
  decide +kernel

private theorem sixCheck_12672 : sixRangeChecks 12672 32 := by
  decide +kernel

private theorem sixCheck_12704 : sixRangeChecks 12704 32 := by
  decide +kernel

private theorem sixCheck_12736 : sixRangeChecks 12736 32 := by
  decide +kernel

private theorem sixCheck_12768 : sixRangeChecks 12768 32 := by
  decide +kernel

private theorem sixGroup_12288 : sixRangeChecks 12288 512 :=
  (sixRangeChecks_append 12288 256 256
    (sixRangeChecks_append 12288 128 128
      (sixRangeChecks_append 12288 64 64
        (sixRangeChecks_append 12288 32 32
          sixCheck_12288
          sixCheck_12320)
        (sixRangeChecks_append 12352 32 32
          sixCheck_12352
          sixCheck_12384))
      (sixRangeChecks_append 12416 64 64
        (sixRangeChecks_append 12416 32 32
          sixCheck_12416
          sixCheck_12448)
        (sixRangeChecks_append 12480 32 32
          sixCheck_12480
          sixCheck_12512)))
    (sixRangeChecks_append 12544 128 128
      (sixRangeChecks_append 12544 64 64
        (sixRangeChecks_append 12544 32 32
          sixCheck_12544
          sixCheck_12576)
        (sixRangeChecks_append 12608 32 32
          sixCheck_12608
          sixCheck_12640))
      (sixRangeChecks_append 12672 64 64
        (sixRangeChecks_append 12672 32 32
          sixCheck_12672
          sixCheck_12704)
        (sixRangeChecks_append 12736 32 32
          sixCheck_12736
          sixCheck_12768))))

private theorem sixCheck_12800 : sixRangeChecks 12800 32 := by
  decide +kernel

private theorem sixCheck_12832 : sixRangeChecks 12832 32 := by
  decide +kernel

private theorem sixCheck_12864 : sixRangeChecks 12864 32 := by
  decide +kernel

private theorem sixCheck_12896 : sixRangeChecks 12896 32 := by
  decide +kernel

private theorem sixCheck_12928 : sixRangeChecks 12928 32 := by
  decide +kernel

private theorem sixCheck_12960 : sixRangeChecks 12960 32 := by
  decide +kernel

private theorem sixCheck_12992 : sixRangeChecks 12992 32 := by
  decide +kernel

private theorem sixCheck_13024 : sixRangeChecks 13024 32 := by
  decide +kernel

private theorem sixCheck_13056 : sixRangeChecks 13056 32 := by
  decide +kernel

private theorem sixCheck_13088 : sixRangeChecks 13088 32 := by
  decide +kernel

private theorem sixCheck_13120 : sixRangeChecks 13120 32 := by
  decide +kernel

private theorem sixCheck_13152 : sixRangeChecks 13152 32 := by
  decide +kernel

private theorem sixCheck_13184 : sixRangeChecks 13184 32 := by
  decide +kernel

private theorem sixCheck_13216 : sixRangeChecks 13216 32 := by
  decide +kernel

private theorem sixCheck_13248 : sixRangeChecks 13248 32 := by
  decide +kernel

private theorem sixCheck_13280 : sixRangeChecks 13280 32 := by
  decide +kernel

private theorem sixGroup_12800 : sixRangeChecks 12800 512 :=
  (sixRangeChecks_append 12800 256 256
    (sixRangeChecks_append 12800 128 128
      (sixRangeChecks_append 12800 64 64
        (sixRangeChecks_append 12800 32 32
          sixCheck_12800
          sixCheck_12832)
        (sixRangeChecks_append 12864 32 32
          sixCheck_12864
          sixCheck_12896))
      (sixRangeChecks_append 12928 64 64
        (sixRangeChecks_append 12928 32 32
          sixCheck_12928
          sixCheck_12960)
        (sixRangeChecks_append 12992 32 32
          sixCheck_12992
          sixCheck_13024)))
    (sixRangeChecks_append 13056 128 128
      (sixRangeChecks_append 13056 64 64
        (sixRangeChecks_append 13056 32 32
          sixCheck_13056
          sixCheck_13088)
        (sixRangeChecks_append 13120 32 32
          sixCheck_13120
          sixCheck_13152))
      (sixRangeChecks_append 13184 64 64
        (sixRangeChecks_append 13184 32 32
          sixCheck_13184
          sixCheck_13216)
        (sixRangeChecks_append 13248 32 32
          sixCheck_13248
          sixCheck_13280))))

private theorem sixCheck_13312 : sixRangeChecks 13312 32 := by
  decide +kernel

private theorem sixCheck_13344 : sixRangeChecks 13344 32 := by
  decide +kernel

private theorem sixCheck_13376 : sixRangeChecks 13376 32 := by
  decide +kernel

private theorem sixCheck_13408 : sixRangeChecks 13408 32 := by
  decide +kernel

private theorem sixCheck_13440 : sixRangeChecks 13440 32 := by
  decide +kernel

private theorem sixCheck_13472 : sixRangeChecks 13472 32 := by
  decide +kernel

private theorem sixCheck_13504 : sixRangeChecks 13504 32 := by
  decide +kernel

private theorem sixCheck_13536 : sixRangeChecks 13536 32 := by
  decide +kernel

private theorem sixCheck_13568 : sixRangeChecks 13568 32 := by
  decide +kernel

private theorem sixCheck_13600 : sixRangeChecks 13600 32 := by
  decide +kernel

private theorem sixCheck_13632 : sixRangeChecks 13632 32 := by
  decide +kernel

private theorem sixCheck_13664 : sixRangeChecks 13664 32 := by
  decide +kernel

private theorem sixCheck_13696 : sixRangeChecks 13696 32 := by
  decide +kernel

private theorem sixCheck_13728 : sixRangeChecks 13728 32 := by
  decide +kernel

private theorem sixCheck_13760 : sixRangeChecks 13760 32 := by
  decide +kernel

private theorem sixCheck_13792 : sixRangeChecks 13792 32 := by
  decide +kernel

private theorem sixGroup_13312 : sixRangeChecks 13312 512 :=
  (sixRangeChecks_append 13312 256 256
    (sixRangeChecks_append 13312 128 128
      (sixRangeChecks_append 13312 64 64
        (sixRangeChecks_append 13312 32 32
          sixCheck_13312
          sixCheck_13344)
        (sixRangeChecks_append 13376 32 32
          sixCheck_13376
          sixCheck_13408))
      (sixRangeChecks_append 13440 64 64
        (sixRangeChecks_append 13440 32 32
          sixCheck_13440
          sixCheck_13472)
        (sixRangeChecks_append 13504 32 32
          sixCheck_13504
          sixCheck_13536)))
    (sixRangeChecks_append 13568 128 128
      (sixRangeChecks_append 13568 64 64
        (sixRangeChecks_append 13568 32 32
          sixCheck_13568
          sixCheck_13600)
        (sixRangeChecks_append 13632 32 32
          sixCheck_13632
          sixCheck_13664))
      (sixRangeChecks_append 13696 64 64
        (sixRangeChecks_append 13696 32 32
          sixCheck_13696
          sixCheck_13728)
        (sixRangeChecks_append 13760 32 32
          sixCheck_13760
          sixCheck_13792))))

private theorem sixCheck_13824 : sixRangeChecks 13824 32 := by
  decide +kernel

private theorem sixCheck_13856 : sixRangeChecks 13856 32 := by
  decide +kernel

private theorem sixCheck_13888 : sixRangeChecks 13888 32 := by
  decide +kernel

private theorem sixCheck_13920 : sixRangeChecks 13920 32 := by
  decide +kernel

private theorem sixCheck_13952 : sixRangeChecks 13952 32 := by
  decide +kernel

private theorem sixCheck_13984 : sixRangeChecks 13984 32 := by
  decide +kernel

private theorem sixCheck_14016 : sixRangeChecks 14016 32 := by
  decide +kernel

private theorem sixCheck_14048 : sixRangeChecks 14048 32 := by
  decide +kernel

private theorem sixCheck_14080 : sixRangeChecks 14080 32 := by
  decide +kernel

private theorem sixCheck_14112 : sixRangeChecks 14112 32 := by
  decide +kernel

private theorem sixCheck_14144 : sixRangeChecks 14144 32 := by
  decide +kernel

private theorem sixCheck_14176 : sixRangeChecks 14176 32 := by
  decide +kernel

private theorem sixCheck_14208 : sixRangeChecks 14208 32 := by
  decide +kernel

private theorem sixCheck_14240 : sixRangeChecks 14240 32 := by
  decide +kernel

private theorem sixCheck_14272 : sixRangeChecks 14272 32 := by
  decide +kernel

private theorem sixCheck_14304 : sixRangeChecks 14304 32 := by
  decide +kernel

private theorem sixGroup_13824 : sixRangeChecks 13824 512 :=
  (sixRangeChecks_append 13824 256 256
    (sixRangeChecks_append 13824 128 128
      (sixRangeChecks_append 13824 64 64
        (sixRangeChecks_append 13824 32 32
          sixCheck_13824
          sixCheck_13856)
        (sixRangeChecks_append 13888 32 32
          sixCheck_13888
          sixCheck_13920))
      (sixRangeChecks_append 13952 64 64
        (sixRangeChecks_append 13952 32 32
          sixCheck_13952
          sixCheck_13984)
        (sixRangeChecks_append 14016 32 32
          sixCheck_14016
          sixCheck_14048)))
    (sixRangeChecks_append 14080 128 128
      (sixRangeChecks_append 14080 64 64
        (sixRangeChecks_append 14080 32 32
          sixCheck_14080
          sixCheck_14112)
        (sixRangeChecks_append 14144 32 32
          sixCheck_14144
          sixCheck_14176))
      (sixRangeChecks_append 14208 64 64
        (sixRangeChecks_append 14208 32 32
          sixCheck_14208
          sixCheck_14240)
        (sixRangeChecks_append 14272 32 32
          sixCheck_14272
          sixCheck_14304))))

private theorem sixCheck_14336 : sixRangeChecks 14336 32 := by
  decide +kernel

private theorem sixCheck_14368 : sixRangeChecks 14368 32 := by
  decide +kernel

private theorem sixCheck_14400 : sixRangeChecks 14400 32 := by
  decide +kernel

private theorem sixCheck_14432 : sixRangeChecks 14432 32 := by
  decide +kernel

private theorem sixCheck_14464 : sixRangeChecks 14464 32 := by
  decide +kernel

private theorem sixCheck_14496 : sixRangeChecks 14496 32 := by
  decide +kernel

private theorem sixCheck_14528 : sixRangeChecks 14528 32 := by
  decide +kernel

private theorem sixCheck_14560 : sixRangeChecks 14560 32 := by
  decide +kernel

private theorem sixCheck_14592 : sixRangeChecks 14592 32 := by
  decide +kernel

private theorem sixCheck_14624 : sixRangeChecks 14624 32 := by
  decide +kernel

private theorem sixCheck_14656 : sixRangeChecks 14656 32 := by
  decide +kernel

private theorem sixCheck_14688 : sixRangeChecks 14688 32 := by
  decide +kernel

private theorem sixCheck_14720 : sixRangeChecks 14720 32 := by
  decide +kernel

private theorem sixCheck_14752 : sixRangeChecks 14752 32 := by
  decide +kernel

private theorem sixCheck_14784 : sixRangeChecks 14784 32 := by
  decide +kernel

private theorem sixCheck_14816 : sixRangeChecks 14816 32 := by
  decide +kernel

private theorem sixGroup_14336 : sixRangeChecks 14336 512 :=
  (sixRangeChecks_append 14336 256 256
    (sixRangeChecks_append 14336 128 128
      (sixRangeChecks_append 14336 64 64
        (sixRangeChecks_append 14336 32 32
          sixCheck_14336
          sixCheck_14368)
        (sixRangeChecks_append 14400 32 32
          sixCheck_14400
          sixCheck_14432))
      (sixRangeChecks_append 14464 64 64
        (sixRangeChecks_append 14464 32 32
          sixCheck_14464
          sixCheck_14496)
        (sixRangeChecks_append 14528 32 32
          sixCheck_14528
          sixCheck_14560)))
    (sixRangeChecks_append 14592 128 128
      (sixRangeChecks_append 14592 64 64
        (sixRangeChecks_append 14592 32 32
          sixCheck_14592
          sixCheck_14624)
        (sixRangeChecks_append 14656 32 32
          sixCheck_14656
          sixCheck_14688))
      (sixRangeChecks_append 14720 64 64
        (sixRangeChecks_append 14720 32 32
          sixCheck_14720
          sixCheck_14752)
        (sixRangeChecks_append 14784 32 32
          sixCheck_14784
          sixCheck_14816))))

private theorem sixCheck_14848 : sixRangeChecks 14848 32 := by
  decide +kernel

private theorem sixCheck_14880 : sixRangeChecks 14880 32 := by
  decide +kernel

private theorem sixCheck_14912 : sixRangeChecks 14912 32 := by
  decide +kernel

private theorem sixCheck_14944 : sixRangeChecks 14944 32 := by
  decide +kernel

private theorem sixCheck_14976 : sixRangeChecks 14976 32 := by
  decide +kernel

private theorem sixCheck_15008 : sixRangeChecks 15008 32 := by
  decide +kernel

private theorem sixCheck_15040 : sixRangeChecks 15040 32 := by
  decide +kernel

private theorem sixCheck_15072 : sixRangeChecks 15072 32 := by
  decide +kernel

private theorem sixCheck_15104 : sixRangeChecks 15104 32 := by
  decide +kernel

private theorem sixCheck_15136 : sixRangeChecks 15136 32 := by
  decide +kernel

private theorem sixCheck_15168 : sixRangeChecks 15168 32 := by
  decide +kernel

private theorem sixCheck_15200 : sixRangeChecks 15200 32 := by
  decide +kernel

private theorem sixCheck_15232 : sixRangeChecks 15232 32 := by
  decide +kernel

private theorem sixCheck_15264 : sixRangeChecks 15264 32 := by
  decide +kernel

private theorem sixCheck_15296 : sixRangeChecks 15296 32 := by
  decide +kernel

private theorem sixCheck_15328 : sixRangeChecks 15328 32 := by
  decide +kernel

private theorem sixGroup_14848 : sixRangeChecks 14848 512 :=
  (sixRangeChecks_append 14848 256 256
    (sixRangeChecks_append 14848 128 128
      (sixRangeChecks_append 14848 64 64
        (sixRangeChecks_append 14848 32 32
          sixCheck_14848
          sixCheck_14880)
        (sixRangeChecks_append 14912 32 32
          sixCheck_14912
          sixCheck_14944))
      (sixRangeChecks_append 14976 64 64
        (sixRangeChecks_append 14976 32 32
          sixCheck_14976
          sixCheck_15008)
        (sixRangeChecks_append 15040 32 32
          sixCheck_15040
          sixCheck_15072)))
    (sixRangeChecks_append 15104 128 128
      (sixRangeChecks_append 15104 64 64
        (sixRangeChecks_append 15104 32 32
          sixCheck_15104
          sixCheck_15136)
        (sixRangeChecks_append 15168 32 32
          sixCheck_15168
          sixCheck_15200))
      (sixRangeChecks_append 15232 64 64
        (sixRangeChecks_append 15232 32 32
          sixCheck_15232
          sixCheck_15264)
        (sixRangeChecks_append 15296 32 32
          sixCheck_15296
          sixCheck_15328))))

private theorem sixCheck_15360 : sixRangeChecks 15360 32 := by
  decide +kernel

private theorem sixCheck_15392 : sixRangeChecks 15392 32 := by
  decide +kernel

private theorem sixCheck_15424 : sixRangeChecks 15424 32 := by
  decide +kernel

private theorem sixCheck_15456 : sixRangeChecks 15456 32 := by
  decide +kernel

private theorem sixCheck_15488 : sixRangeChecks 15488 32 := by
  decide +kernel

private theorem sixCheck_15520 : sixRangeChecks 15520 32 := by
  decide +kernel

private theorem sixCheck_15552 : sixRangeChecks 15552 32 := by
  decide +kernel

private theorem sixCheck_15584 : sixRangeChecks 15584 32 := by
  decide +kernel

private theorem sixCheck_15616 : sixRangeChecks 15616 32 := by
  decide +kernel

private theorem sixCheck_15648 : sixRangeChecks 15648 32 := by
  decide +kernel

private theorem sixCheck_15680 : sixRangeChecks 15680 32 := by
  decide +kernel

private theorem sixCheck_15712 : sixRangeChecks 15712 32 := by
  decide +kernel

private theorem sixCheck_15744 : sixRangeChecks 15744 32 := by
  decide +kernel

private theorem sixCheck_15776 : sixRangeChecks 15776 32 := by
  decide +kernel

private theorem sixCheck_15808 : sixRangeChecks 15808 32 := by
  decide +kernel

private theorem sixCheck_15840 : sixRangeChecks 15840 32 := by
  decide +kernel

private theorem sixGroup_15360 : sixRangeChecks 15360 512 :=
  (sixRangeChecks_append 15360 256 256
    (sixRangeChecks_append 15360 128 128
      (sixRangeChecks_append 15360 64 64
        (sixRangeChecks_append 15360 32 32
          sixCheck_15360
          sixCheck_15392)
        (sixRangeChecks_append 15424 32 32
          sixCheck_15424
          sixCheck_15456))
      (sixRangeChecks_append 15488 64 64
        (sixRangeChecks_append 15488 32 32
          sixCheck_15488
          sixCheck_15520)
        (sixRangeChecks_append 15552 32 32
          sixCheck_15552
          sixCheck_15584)))
    (sixRangeChecks_append 15616 128 128
      (sixRangeChecks_append 15616 64 64
        (sixRangeChecks_append 15616 32 32
          sixCheck_15616
          sixCheck_15648)
        (sixRangeChecks_append 15680 32 32
          sixCheck_15680
          sixCheck_15712))
      (sixRangeChecks_append 15744 64 64
        (sixRangeChecks_append 15744 32 32
          sixCheck_15744
          sixCheck_15776)
        (sixRangeChecks_append 15808 32 32
          sixCheck_15808
          sixCheck_15840))))

private theorem sixCheck_15872 : sixRangeChecks 15872 32 := by
  decide +kernel

private theorem sixCheck_15904 : sixRangeChecks 15904 32 := by
  decide +kernel

private theorem sixCheck_15936 : sixRangeChecks 15936 32 := by
  decide +kernel

private theorem sixCheck_15968 : sixRangeChecks 15968 32 := by
  decide +kernel

private theorem sixCheck_16000 : sixRangeChecks 16000 32 := by
  decide +kernel

private theorem sixCheck_16032 : sixRangeChecks 16032 32 := by
  decide +kernel

private theorem sixCheck_16064 : sixRangeChecks 16064 32 := by
  decide +kernel

private theorem sixCheck_16096 : sixRangeChecks 16096 32 := by
  decide +kernel

private theorem sixCheck_16128 : sixRangeChecks 16128 32 := by
  decide +kernel

private theorem sixCheck_16160 : sixRangeChecks 16160 32 := by
  decide +kernel

private theorem sixCheck_16192 : sixRangeChecks 16192 32 := by
  decide +kernel

private theorem sixCheck_16224 : sixRangeChecks 16224 32 := by
  decide +kernel

private theorem sixCheck_16256 : sixRangeChecks 16256 32 := by
  decide +kernel

private theorem sixCheck_16288 : sixRangeChecks 16288 32 := by
  decide +kernel

private theorem sixCheck_16320 : sixRangeChecks 16320 32 := by
  decide +kernel

private theorem sixCheck_16352 : sixRangeChecks 16352 32 := by
  decide +kernel

private theorem sixGroup_15872 : sixRangeChecks 15872 512 :=
  (sixRangeChecks_append 15872 256 256
    (sixRangeChecks_append 15872 128 128
      (sixRangeChecks_append 15872 64 64
        (sixRangeChecks_append 15872 32 32
          sixCheck_15872
          sixCheck_15904)
        (sixRangeChecks_append 15936 32 32
          sixCheck_15936
          sixCheck_15968))
      (sixRangeChecks_append 16000 64 64
        (sixRangeChecks_append 16000 32 32
          sixCheck_16000
          sixCheck_16032)
        (sixRangeChecks_append 16064 32 32
          sixCheck_16064
          sixCheck_16096)))
    (sixRangeChecks_append 16128 128 128
      (sixRangeChecks_append 16128 64 64
        (sixRangeChecks_append 16128 32 32
          sixCheck_16128
          sixCheck_16160)
        (sixRangeChecks_append 16192 32 32
          sixCheck_16192
          sixCheck_16224))
      (sixRangeChecks_append 16256 64 64
        (sixRangeChecks_append 16256 32 32
          sixCheck_16256
          sixCheck_16288)
        (sixRangeChecks_append 16320 32 32
          sixCheck_16320
          sixCheck_16352))))

private theorem sixAllChecks : sixRangeChecks 0 16384 :=
  (sixRangeChecks_append 0 8192 8192
    (sixRangeChecks_append 0 4096 4096
      (sixRangeChecks_append 0 2048 2048
        (sixRangeChecks_append 0 1024 1024
          (sixRangeChecks_append 0 512 512
            sixGroup_00000
            sixGroup_00512)
          (sixRangeChecks_append 1024 512 512
            sixGroup_01024
            sixGroup_01536))
        (sixRangeChecks_append 2048 1024 1024
          (sixRangeChecks_append 2048 512 512
            sixGroup_02048
            sixGroup_02560)
          (sixRangeChecks_append 3072 512 512
            sixGroup_03072
            sixGroup_03584)))
      (sixRangeChecks_append 4096 2048 2048
        (sixRangeChecks_append 4096 1024 1024
          (sixRangeChecks_append 4096 512 512
            sixGroup_04096
            sixGroup_04608)
          (sixRangeChecks_append 5120 512 512
            sixGroup_05120
            sixGroup_05632))
        (sixRangeChecks_append 6144 1024 1024
          (sixRangeChecks_append 6144 512 512
            sixGroup_06144
            sixGroup_06656)
          (sixRangeChecks_append 7168 512 512
            sixGroup_07168
            sixGroup_07680))))
    (sixRangeChecks_append 8192 4096 4096
      (sixRangeChecks_append 8192 2048 2048
        (sixRangeChecks_append 8192 1024 1024
          (sixRangeChecks_append 8192 512 512
            sixGroup_08192
            sixGroup_08704)
          (sixRangeChecks_append 9216 512 512
            sixGroup_09216
            sixGroup_09728))
        (sixRangeChecks_append 10240 1024 1024
          (sixRangeChecks_append 10240 512 512
            sixGroup_10240
            sixGroup_10752)
          (sixRangeChecks_append 11264 512 512
            sixGroup_11264
            sixGroup_11776)))
      (sixRangeChecks_append 12288 2048 2048
        (sixRangeChecks_append 12288 1024 1024
          (sixRangeChecks_append 12288 512 512
            sixGroup_12288
            sixGroup_12800)
          (sixRangeChecks_append 13312 512 512
            sixGroup_13312
            sixGroup_13824))
        (sixRangeChecks_append 14336 1024 1024
          (sixRangeChecks_append 14336 512 512
            sixGroup_14336
            sixGroup_14848)
          (sixRangeChecks_append 15360 512 512
            sixGroup_15360
            sixGroup_15872)))))

private theorem sixRadialCheck (x : ℕ) (hx : x < 16384) : radialCheckSix x = true :=
  List.all_eq_true.mp sixAllChecks x (List.mem_range'.mpr ⟨x, hx, by simp⟩)

private theorem quadraticFalseAtSix (s : ℕ → ℤ)
    (hs : EdgeSigns s 6) (hl : ModFourLabel s 6 false true false)
    (hd : (matchingPolynomial s 6).natDegree ≤ 3) :
    (matchingPolynomial s 6).coeff 3 = 0 := by
  have core (t : ℕ → ℤ) (ht : EdgeSigns t 6) (htl : ModFourLabel t 6 false true false)
      (htd : (matchingPolynomial t 6).natDegree ≤ 3) (hp : t (halfSize 6 - 2) = 1) :
      (matchingPolynomial t 6).coeff 3 = 0 := by
    obtain ⟨x, hx, heq⟩ := six_has_certificate_coordinate t ht htl hp htd
    exact six_check_sound x (sixRadialCheck x hx) (matchingPolynomial t 6) heq htd
  rcases hs (halfSize 6 - 2) (by decide) with hp | hn
  · exact core s hs hl hd hp
  · have hs' : EdgeSigns (fun i => -s i) 6 := by
      intro i hi
      rcases hs i hi with h | h <;> simp [h]
    have hd' : (matchingPolynomial (fun i => -s i) 6).natDegree ≤ 3 :=
      (matchingPolynomial_negate_degree s 6).trans_le hd
    have hz := core (fun i => -s i) hs' (mod_four_label_negate hl) hd' (by simp [hn])
    unfold matchingPolynomial at hz ⊢
    rw [signed_coeff_negate] at hz
    norm_num at hz
    exact hz

private theorem degreeThreeExclusionLarge (s : ℕ → ℤ) (K : ℕ) (hK : 7 ≤ K)
    (hs : EdgeSigns s K) (hl : ModFourLabel s K false true false) :
    (matchingPolynomial s K).natDegree ≠ 3 := by
  intro hd
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 3 := ⟨K - 3, by omega⟩
  have hk : 4 ≤ k := by omega
  obtain ⟨t, ht, _, heq⟩ := all_signs s (k + 3) hs
  have htl : ModFourLabel t (k + 3) false true false := by
    unfold ModFourLabel
    rw [heq]
    exact hl
  have htd : (matchingPolynomial t (k + 3)).natDegree = 3 := heq ▸ hd
  have core (r : ℕ → ℤ) (hr : ∀ i, r i = 1 ∨ r i = -1)
      (hrl : ModFourLabel r (k + 3) false true false)
      (hrd : (matchingPolynomial r (k + 3)).natDegree = 3)
      (hrc : r (halfSize (k + 3) - 2) = 1) : False := by
    obtain ⟨hf, hp⟩ := quadratic_false_large_left_structure r k hk hr hrl hrd.le hrc
    by_cases hzero : ∀ j < 2 ^ k, diagonalWeight r (2 * j) = 0
    · have htwo := ordinary_fold_degree_two_of_pairs_zero r k hk hr hrl hp hzero hrd.le
      omega
    · push Not at hzero
      exact ordinary_fold_cubic_exclusion r k hk hr hrl hf hp hzero hrd
  rcases ht (halfSize (k + 3) - 2) with hc | hc
  · exact core t ht htl htd hc
  · apply core (fun i => -t i) _ (mod_four_label_negate htl)
      ((matchingPolynomial_negate_degree t (k + 3)).trans htd) (by simp [hc])
    intro i
    rcases ht i with h | h <;> simp [h]

private theorem degreeThreeExclusion (s : ℕ → ℤ) (K : ℕ) (hK : 4 ≤ K)
    (hs : EdgeSigns s K) : (matchingPolynomial s K).natDegree ≠ 3 := by
  intro hd
  obtain ⟨hlevel, hl, _, _⟩ := degree_three_remaining s K hK hs hd
  rcases hlevel with rfl | hlarge
  · have hcoeff : (matchingPolynomial s 6).coeff 3 ≠ 0 := by
      rw [← hd, ← leadingCoeff, leadingCoeff_ne_zero]
      intro hz
      simp [hz] at hd
    exact hcoeff (quadraticFalseAtSix s hs hl hd.le)
  · exact degreeThreeExclusionLarge s K hlarge hs hl hd

theorem wishpool_solution : wishpool_target_prop := by
  intro K hK
  have hcount : Nat.card {w : BlattnerSignWord K // degree K w = 2} = 3 * 2 ^ (K - 1) :=
    card_degree_two_unconditional K hK
  have hnoCubic (w : BlattnerSignWord K) : degree K w ≠ 3 :=
    degreeThreeExclusion (edgeSign w) K hK (fun i _ => edgeSign_sign w i)
  have hnoMultiplicity (w : BlattnerSignWord K) : zeroMultiplicity K w ≠ (2 ^ K - 1) - 6 := by
    intro hm
    have hsq (i : ℕ) (hi : i < 2 ^ K - 2) : entry w i ^ 2 = (edgeSign w i : ℂ) := by
      cases hw : w ⟨i, hi⟩ <;> simp [entry, edgeSign, sign, hi, hw, Complex.I_sq]
    exact hnoCubic w
      ((corless_multiplicity_eq_sub_six_iff (edgeSign w) (entry w) K hK
        (fun i _ => edgeSign_sign w i) hsq).mp hm)
  simpa only [blattnerDegree_upstream, blattnerZeroMultiplicity_upstream] using
    And.intro hcount (And.intro hnoCubic hnoMultiplicity)
