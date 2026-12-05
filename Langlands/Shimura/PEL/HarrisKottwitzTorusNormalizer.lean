import Langlands.GroupScheme.Reductive.GeneralLinearWeyl
import Langlands.Shimura.PEL.HarrisKottwitzWeylQuotient
import Langlands.Shimura.Unitary.Signature

/-!
# Diagonal torus normalizers in the Harris matrix charts

The action of the normalizer on the coordinate lines is the permutation action
on the characters of the diagonal torus.
-/

namespace Langlands.Shimura.KottwitzReal

open Langlands.GroupScheme.GeneralLinear

local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "GL" n => (Mat n)ˣ

variable {n : ℕ}

private abbrev diagonalUnits (d : Fin n → ℂˣ) : GL n :=
  diagonalTorusUnits.{0} (Fin n) ℂ fun i => d i.down

/-- The diagonal torus in the complex general linear group. -/
def complexDiagonalTorus (n : ℕ) : Subgroup (GL n) :=
  (diagonalTorusUnits.{0} (Fin n) ℂ).range

private theorem diagonalUnits_mem (d : Fin n → ℂˣ) :
    diagonalUnits d ∈ complexDiagonalTorus n :=
  ⟨fun i => d i.down, rfl⟩

private theorem exists_ne_zero_in_row (g : GL n) (i : Fin n) :
    ∃ j, (g : Mat n) i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun m : Mat n => m i i) g.val_inv
  simp [Matrix.mul_apply, h] at he

private theorem exists_ne_zero_in_column (g : GL n) (j : Fin n) :
    ∃ i, (g : Mat n) i j ≠ 0 := by
  by_contra! h
  have he := congrArg (fun m : Mat n => m j j) g.inv_val
  simp [Matrix.mul_apply, h] at he

theorem mem_complexDiagonalTorus_iff (g : GL n) :
    g ∈ complexDiagonalTorus n ↔ ∀ i j, i ≠ j → (g : Mat n) i j = 0 := by
  constructor
  · rintro ⟨d, rfl⟩ i j hij
    rw [coe_diagonalTorusUnits, Matrix.diagonal_apply_ne _ hij]
  · intro h
    have hd (i : Fin n) : (g : Mat n) i i ≠ 0 := by
      obtain ⟨j, hj⟩ := exists_ne_zero_in_row g i
      by_cases hij : i = j
      · simpa [hij] using hj
      · exact (hj (h i j hij)).elim
    refine ⟨fun i => Units.mk0 _ (hd i.down), Units.ext ?_⟩
    rw [coe_diagonalTorusUnits]
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij, h i j hij]

private def signFlip (j : Fin n) : GL n :=
  diagonalUnits fun k => if k = j then -1 else 1

private theorem signFlip_mem_complexDiagonalTorus (j : Fin n) :
    signFlip j ∈ complexDiagonalTorus n :=
  diagonalUnits_mem fun k => if k = j then -1 else 1

private theorem coe_signFlip (j : Fin n) :
    (signFlip j : Mat n) = Matrix.diagonal fun k => if k = j then -1 else 1 := by
  rw [signFlip, coe_diagonalTorusUnits]
  congr
  funext k
  split_ifs <;> simp_all

private def HasPermutationSupport (g : GL n) (w : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j, i ≠ w j → (g : Mat n) i j = 0

private theorem exists_permutationSupport (g : GL n)
    (h : ∀ j, g * signFlip j * g⁻¹ ∈ complexDiagonalTorus n) :
    ∃ w, HasPermutationSupport g w := by
  classical
  have rowUnique (i j k : Fin n) (hj : (g : Mat n) i j ≠ 0) (hk : (g : Mat n) i k ≠ 0) :
      j = k := by
    by_contra hne
    obtain ⟨d, hd⟩ := h j
    have he : g * signFlip j = diagonalTorusUnits (Fin n) ℂ d * g := by
      rw [hd, mul_assoc, inv_mul_cancel, mul_one]
    have hEntry (l : Fin n) :
        (g : Mat n) i l * (if l = j then -1 else 1) = (d ⟨i⟩ : ℂ) * (g : Mat n) i l := by
      have he' := congrArg (fun x : GL n => (x : Mat n) i l) he
      simpa only [Units.val_mul, coe_signFlip, coe_diagonalTorusUnits,
        Matrix.mul_diagonal, Matrix.diagonal_mul] using he'
    have hD (l : Fin n) (hl : (g : Mat n) i l ≠ 0) :
        (if l = j then -1 else 1) = (d ⟨i⟩ : ℂ) := by
      apply mul_left_cancel₀ hl
      rw [hEntry, mul_comm]
    have hjk : (-1 : ℂ) = 1 := by
      simpa [Ne.symm hne] using (hD j hj).trans (hD k hk).symm
    norm_num at hjk
  choose f hf using exists_ne_zero_in_row g
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := exists_ne_zero_in_column g j
    exact ⟨i, rowUnique i _ _ (hf i) hi⟩
  let e := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  refine ⟨e.symm, fun i j hij => ?_⟩
  by_contra hn
  have he : e i = j := rowUnique i _ _ (hf i) hn
  exact hij (e.eq_symm_apply.mpr he)

private theorem permutationSupport_unique {g : GL n} {w v : Equiv.Perm (Fin n)}
    (hw : HasPermutationSupport g w) (hv : HasPermutationSupport g v) : w = v := by
  apply Equiv.ext
  intro j
  obtain ⟨i, hi⟩ := exists_ne_zero_in_column g j
  exact (not_ne_iff.mp (fun h => hi (hw i j h))).symm.trans
    (not_ne_iff.mp (fun h => hi (hv i j h)))

private theorem permutationSupport_mul {g h : GL n} {w v : Equiv.Perm (Fin n)}
    (hw : HasPermutationSupport g w) (hv : HasPermutationSupport h v) :
    HasPermutationSupport (g * h) (w * v) := by
  intro i j hij
  rw [Units.val_mul, Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = v j
  · subst k
    rw [hw _ _ hij, zero_mul]
  · rw [hv _ _ hk, mul_zero]

private theorem conj_diagonalUnits {g : GL n} {w : Equiv.Perm (Fin n)}
    (hw : HasPermutationSupport g w) (d : Fin n → ℂˣ) :
    g * diagonalUnits d * g⁻¹ = diagonalUnits (d ∘ w.symm) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, coe_diagonalTorusUnits]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = w j
  · subst i
    simp [mul_comm]
  · rw [hw i j hij, zero_mul, mul_zero]

private theorem mem_normalizer_of_permutationSupport {g : GL n}
    {w : Equiv.Perm (Fin n)} (hw : HasPermutationSupport g w) :
    g ∈ Subgroup.normalizer (complexDiagonalTorus n : Set (GL n)) := by
  rw [Subgroup.mem_normalizer_iff_map_conj_eq]
  apply le_antisymm
  · rintro _ ⟨x, ⟨d, rfl⟩, rfl⟩
    change (g * diagonalUnits (fun i => d ⟨i⟩) * g⁻¹) ∈ complexDiagonalTorus n
    rw [conj_diagonalUnits hw]
    exact diagonalUnits_mem _
  · rintro _ ⟨d, rfl⟩
    refine ⟨diagonalUnits fun i => d ⟨w i⟩, diagonalUnits_mem _, ?_⟩
    change g * diagonalUnits (fun i => d ⟨w i⟩) * g⁻¹ = _
    rw [conj_diagonalUnits hw]
    apply Units.ext
    simp [coe_diagonalTorusUnits, Function.comp_def]

/-- The normalizer of the diagonal torus in the complex group. -/
abbrev ComplexDiagonalNormalizer (n : ℕ) :=
  Subgroup.normalizer (complexDiagonalTorus n : Set (GL n))

private theorem complexNormalizer_permutationSupport (g : ComplexDiagonalNormalizer n) :
    ∃ w, HasPermutationSupport g.val w := by
  apply exists_permutationSupport
  intro j
  exact (Subgroup.mem_normalizer_iff.mp g.property _).mp (signFlip_mem_complexDiagonalTorus j)

/-- A normalizing matrix sends the coordinate line of index `j` to that of index `w j`. -/
noncomputable def complexWeylPermutation (n : ℕ) :
    ComplexDiagonalNormalizer n →* Equiv.Perm (Fin n) where
  toFun g := (complexNormalizer_permutationSupport g).choose
  map_one' := by
    apply permutationSupport_unique (complexNormalizer_permutationSupport 1).choose_spec
    intro i j hij
    exact Matrix.one_apply_ne hij
  map_mul' g h := permutationSupport_unique
    (complexNormalizer_permutationSupport (g * h)).choose_spec
    (permutationSupport_mul (complexNormalizer_permutationSupport g).choose_spec
      (complexNormalizer_permutationSupport h).choose_spec)

private theorem complexWeylPermutation_support (g : ComplexDiagonalNormalizer n) :
    HasPermutationSupport g.val (complexWeylPermutation n g) :=
  (complexNormalizer_permutationSupport g).choose_spec

theorem ker_complexWeylPermutation (n : ℕ) :
    (complexWeylPermutation n).ker = (complexDiagonalTorus n).subgroupOf
      (ComplexDiagonalNormalizer n) := by
  ext g
  change complexWeylPermutation n g = 1 ↔ g.val ∈ complexDiagonalTorus n
  rw [mem_complexDiagonalTorus_iff]
  constructor
  · intro h
    have hs := complexWeylPermutation_support g
    rwa [h] at hs
  · intro hd
    exact permutationSupport_unique (v := 1) (complexWeylPermutation_support g) hd

private theorem permGL_support (w : Equiv.Perm (Fin n)) :
    HasPermutationSupport (permGL ℂ w) w := by
  intro i j hij
  simp [coe_permGL, permMatrix, hij]

theorem complexWeylPermutation_surjective (n : ℕ) :
    Function.Surjective (complexWeylPermutation n) := by
  intro w
  let g : ComplexDiagonalNormalizer n :=
    ⟨permGL ℂ w, mem_normalizer_of_permutationSupport (permGL_support w)⟩
  exact ⟨g, permutationSupport_unique (complexWeylPermutation_support g) (permGL_support w)⟩

/-- The compact diagonal torus in the signature unitary group. -/
noncomputable def signatureDiagonalTorus (n r : ℕ) : Subgroup (signatureUnitary n r) :=
  (complexDiagonalTorus n).comap (signatureUnitary n r).subtype

/-- The real normalizer of the compact diagonal torus in the signature unitary group. -/
noncomputable abbrev SignatureDiagonalNormalizer (n r : ℕ) :=
  Subgroup.normalizer (signatureDiagonalTorus n r : Set (signatureUnitary n r))

private theorem mem_signatureUnitary_iff_form (r : ℕ) (g : GL n) :
    g ∈ signatureUnitary n r ↔
      (g : Mat n) * signatureMatrix n r * star (g : Mat n) = signatureMatrix n r := by
  rw [signatureUnitary, AlgebraInvolution.mem_unitary_iff]
  change (g : Mat n) * (signatureMatrix n r * star (g : Mat n) * signatureMatrix n r) = 1 ↔ _
  rw [← mul_assoc, ← mul_assoc (g : Mat n) (signatureMatrix n r)]
  exact ⟨fun h => by
    have he := congrArg (· * signatureMatrix n r) h
    rwa [mul_assoc, signatureMatrix_sq, mul_one, one_mul] at he,
    fun h => by rw [h, signatureMatrix_sq]⟩

private theorem signFlip_mem_signatureUnitary (r : ℕ) (j : Fin n) :
    signFlip j ∈ signatureUnitary n r := by
  rw [mem_signatureUnitary_iff_form, coe_signFlip]
  let d : Fin n → ℂ := fun i => if i = j then -1 else 1
  change Matrix.diagonal d * signatureMatrix n r * star (Matrix.diagonal d) = signatureMatrix n r
  have hd : star (Matrix.diagonal d) = Matrix.diagonal d := by
    ext i k
    simp only [Matrix.star_apply, Matrix.diagonal_apply, d]
    split_ifs <;> simp_all
  rw [hd, signatureMatrix, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  dsimp [d]
  split_ifs <;> norm_num

private theorem signatureNormalizer_permutationSupport {r : ℕ}
    (g : SignatureDiagonalNormalizer n r) : ∃ w, HasPermutationSupport g.val.val w := by
  apply exists_permutationSupport
  intro j
  let t : signatureUnitary n r := ⟨signFlip j, signFlip_mem_signatureUnitary r j⟩
  have ht : t ∈ signatureDiagonalTorus n r := signFlip_mem_complexDiagonalTorus j
  exact (Subgroup.mem_normalizer_iff.mp g.property t).mp ht

private def signatureNormalizerToComplex (n r : ℕ) :
    SignatureDiagonalNormalizer n r →* ComplexDiagonalNormalizer n where
  toFun g := ⟨g.val.val, mem_normalizer_of_permutationSupport
    (signatureNormalizer_permutationSupport g).choose_spec⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The real normalizer's permutation action on the same coordinate lines. -/
noncomputable def signatureWeylPermutation (n r : ℕ) :
    SignatureDiagonalNormalizer n r →* Equiv.Perm (Fin n) :=
  (complexWeylPermutation n).comp (signatureNormalizerToComplex n r)

theorem ker_signatureWeylPermutation (n r : ℕ) :
    (signatureWeylPermutation n r).ker =
      (signatureDiagonalTorus n r).subgroupOf (SignatureDiagonalNormalizer n r) := by
  ext g
  change signatureNormalizerToComplex n r g ∈ (complexWeylPermutation n).ker ↔
    g.val.val ∈ complexDiagonalTorus n
  rw [ker_complexWeylPermutation]
  rfl

private theorem permutationSupport_preservesSignature {r : ℕ} {g : GL n}
    {w : Equiv.Perm (Fin n)} (hg : g ∈ signatureUnitary n r) (hw : HasPermutationSupport g w)
    (j : Fin n) : (w j).val < r ↔ j.val < r := by
  let z := (g : Mat n) (w j) j
  have hz : z ≠ 0 := by
    obtain ⟨i, hi⟩ := exists_ne_zero_in_column g j
    by_cases h : i = w j
    · simpa [h, z] using hi
    · exact (hi (hw i j h)).elim
  have he := congrArg (fun m : Mat n => m (w j) (w j))
    ((mem_signatureUnitary_iff_form r g).mp hg)
  simp only [signatureMatrix, Matrix.mul_apply (M := (g : Mat n) * _),
    Matrix.mul_diagonal, Matrix.star_apply, Matrix.diagonal_apply_eq] at he
  rw [Finset.sum_eq_single j] at he
  · change z * (if j.val < r then 1 else -1) * star z =
      (if (w j).val < r then 1 else -1) at he
    have hnorm : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_pow, starRingEnd_apply] using Complex.mul_conj' z
    rw [mul_right_comm, hnorm] at he
    have hp : (0 : ℝ) < ‖z‖ ^ 2 := pow_pos (norm_pos_iff.mpr hz) _
    by_cases hj : j.val < r <;> by_cases hwj : (w j).val < r
    · simp [hj, hwj]
    · have hRe := congrArg Complex.re he
      simp only [hj, hwj, ite_true, ite_false, mul_one, Complex.neg_re,
        Complex.one_re, Complex.ofReal_re] at hRe
      linarith
    · have hRe := congrArg Complex.re he
      simp only [hj, hwj, ite_true, ite_false, mul_one, mul_neg, Complex.neg_re,
        Complex.one_re, Complex.ofReal_re] at hRe
      linarith
    · simp [hj, hwj]
  · intro k _ hkj
    rw [hw _ _ (fun h => hkj (w.injective h.symm)), zero_mul, zero_mul]
  · simp

private theorem permGL_star (w : Equiv.Perm (Fin n)) :
    star (permGL ℂ w : Mat n) = (↑((permGL ℂ w)⁻¹) : Mat n) := by
  change star (permMatrix ℂ w) = permMatrix ℂ w⁻¹
  ext i j
  simp only [Matrix.star_apply, permMatrix, Matrix.of_apply]
  change star (if j = w i then (1 : ℂ) else 0) = if i = w.symm j then 1 else 0
  by_cases h : j = w i
  · simp [h]
  · have h' : i ≠ w.symm j := fun he => h (w.symm_apply_eq.mp he.symm)
    simp [h, h']

private theorem permGL_mem_signatureUnitary {r : ℕ} (w : Equiv.Perm (Fin n))
    (hw : ∀ j, (w j).val < r ↔ j.val < r) : permGL ℂ w ∈ signatureUnitary n r := by
  let d : Fin n → ℂˣ := fun i => if i.val < r then 1 else -1
  have hd : (diagonalUnits d : Mat n) = signatureMatrix n r := by
    rw [coe_diagonalTorusUnits, signatureMatrix]
    apply congrArg Matrix.diagonal
    funext j
    dsimp [d]
    split_ifs <;> simp
  rw [mem_signatureUnitary_iff_form, permGL_star, ← hd, ← Units.val_mul, ← Units.val_mul,
    conj_diagonalUnits (permGL_support w)]
  have hD : d ∘ w.symm = d := by
    funext j
    have hj := hw (w.symm j)
    rw [w.apply_symm_apply] at hj
    simp only [Function.comp_apply, d, hj]
  rw [hD]

theorem mem_range_signatureWeylPermutation_iff (n r : ℕ) (w : Equiv.Perm (Fin n)) :
    w ∈ (signatureWeylPermutation n r).range ↔ ∀ j, (w j).val < r ↔ j.val < r := by
  constructor
  · rintro ⟨g, rfl⟩
    exact permutationSupport_preservesSignature g.val.property
      (complexWeylPermutation_support (signatureNormalizerToComplex n r g))
  · intro hw
    let u : signatureUnitary n r := ⟨permGL ℂ w, permGL_mem_signatureUnitary w hw⟩
    have hu : u ∈ SignatureDiagonalNormalizer n r := by
      apply Subgroup.le_normalizer_comap (H := complexDiagonalTorus n)
        (signatureUnitary n r).subtype
      exact mem_normalizer_of_permutationSupport (permGL_support w)
    let g : SignatureDiagonalNormalizer n r := ⟨u, hu⟩
    exact ⟨g, permutationSupport_unique
      (complexWeylPermutation_support (signatureNormalizerToComplex n r g)) (permGL_support w)⟩

/-- The coordinate-line actions identify the complex and signature Weyl groups
with all permutations and with the signature-preserving permutations, respectively. -/
def HarrisTorusNormalizerStatement (n : ℕ) : Prop :=
  Function.Surjective (complexWeylPermutation n) ∧
    (complexWeylPermutation n).ker =
      (complexDiagonalTorus n).subgroupOf (ComplexDiagonalNormalizer n) ∧
    ∀ r : ℕ,
      (signatureWeylPermutation n r).ker =
        (signatureDiagonalTorus n r).subgroupOf (SignatureDiagonalNormalizer n r) ∧
      ∀ w : Equiv.Perm (Fin n), w ∈ (signatureWeylPermutation n r).range ↔
        ∀ j, (w j).val < r ↔ j.val < r

theorem harrisTorusNormalizer (n : ℕ) : HarrisTorusNormalizerStatement n :=
  ⟨complexWeylPermutation_surjective n, ker_complexWeylPermutation n, fun r =>
    ⟨ker_signatureWeylPermutation n r, mem_range_signatureWeylPermutation_iff n r⟩⟩

/-- The coordinate-line action of the product of the Harris real normalizers. -/
noncomputable def harrisSignatureWeylPermutation {I : Type*} [DecidableEq I] (d : I) (n : ℕ) :
    ((τ : I) → SignatureDiagonalNormalizer n (if τ = d then n - 1 else n)) →*
      (I → Equiv.Perm (Fin n)) where
  toFun g τ := signatureWeylPermutation n (if τ = d then n - 1 else n) (g τ)
  map_one' := funext fun τ => map_one (signatureWeylPermutation n (if τ = d then n - 1 else n))
  map_mul' g h := funext fun τ => map_mul (signatureWeylPermutation n _) (g τ) (h τ)

/-- The real product normalizer has exactly the permutation image used in
`HarrisWeylQuotient`. -/
theorem range_harrisSignatureWeylPermutation {I : Type*} [DecidableEq I] (d : I) (hn : 0 < n) :
    (harrisSignatureWeylPermutation d n).range = harrisSignatureWeylSubgroup d hn := by
  ext w
  rw [mem_harrisSignatureWeylSubgroup_iff]
  constructor
  · rintro ⟨g, rfl⟩ τ
    exact (mem_range_signatureWeylPermutation_iff n _ _).mp ⟨g τ, rfl⟩
  · intro hw
    have hτ (τ : I) := (mem_range_signatureWeylPermutation_iff n _ (w τ)).mpr (hw τ)
    exact ⟨fun τ => (hτ τ).choose, funext fun τ => (hτ τ).choose_spec⟩

end Langlands.Shimura.KottwitzReal
