import Langlands.Endoscopy.Classical.SplitBCTorusProof
import Langlands.Endoscopy.Classical.SplitBCConjugationProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalGroups
import Langlands.Weil.Archimedean

/-! # Torus parameters of the complex classical groups

A tuple of continuous characters of `ℂˣ` gives a homomorphism from the complex Weil group
`ℂˣ` to the diagonal torus of the dual classical group. Signed permutations of the tuple give
conjugate homomorphisms: in the dual group for `Sp_{2n}` and `SO_{2n+1}`, in `O_{2m+2}(ℂ)` for
`SO_{2m+2}`, and in `SO_{2m+2}(ℂ)` when the number of inversions is even.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ComplexClassical

open SplitBC SelfDualBlocks ClassicalForm Langlands.Weil.Archimedean
open scoped _root_.Matrix

universe u

/-! ### Coordinates of the split models -/

section Coordinates

variable (b : Family) {n : ℕ}

theorem rev_row_not_lt (i : Fin n) : ¬ (row b i).rev.val < n := by
  have h1 : (row b i).rev.val = size b n - (i.val + 1) := Fin.val_rev _
  have h2 := two_mul_le_size b n
  have h3 := i.isLt
  omega

theorem rev_rev_row_lt (i : Fin n) : (row b i).rev.rev.val < n := by
  rw [Fin.rev_rev]
  exact i.isLt

/-- Every coordinate is a first coordinate, the reversal of one, or the fixed middle one. -/
theorem coord_cases (x : Index b n) :
    (∃ i, x = row b i) ∨ (∃ i, x = (row b i).rev) ∨ (¬ x.val < n ∧ ¬ x.rev.val < n) := by
  by_cases h : x.val < n
  · exact Or.inl ⟨⟨x.val, h⟩, rfl⟩
  by_cases h' : x.rev.val < n
  · exact Or.inr (Or.inl ⟨⟨x.rev.val, h'⟩, (Fin.rev_rev x).symm⟩)
  · exact Or.inr (Or.inr ⟨h, h'⟩)

/-- The symplectic model has no middle coordinate. -/
theorem sp_not_middle (x : Index .sp n) (h : ¬ x.val < n) (h' : ¬ x.rev.val < n) : False := by
  have h1 : x.rev.val = size .sp n - (x.val + 1) := Fin.val_rev _
  have h2 : size .sp n = 2 * n := rfl
  have h3 := x.isLt
  omega

variable {F : Type u} [Field F]

theorem weight_row_eq (t : Fin n → Fˣ) (i : Fin n) : weight b (row b i) t = t i := by
  rw [weight, dite_eq_left (show (row b i).val < n from i.isLt)]
  rfl

theorem weight_rev_row (t : Fin n → Fˣ) (i : Fin n) : weight b (row b i).rev t = (t i)⁻¹ := by
  rw [weight_rev, weight_row_eq]

theorem weight_middle (t : Fin n → Fˣ) {x : Index b n} (h : ¬ x.val < n)
    (h' : ¬ x.rev.val < n) : weight b x t = 1 := by
  rw [weight, dite_eq_right h, dite_eq_right h']
  rfl

/-! ### Signed permutations of the coordinates -/

/-- The extension of a map on the first `n` coordinates by compatibility with reversal.
A middle coordinate is fixed. -/
def revExtend (f : Fin n → Index b n) (x : Index b n) : Index b n :=
  if h : x.val < n then f ⟨x.val, h⟩
  else if h' : x.rev.val < n then (f ⟨x.rev.val, h'⟩).rev else x

theorem revExtend_row (f : Fin n → Index b n) (i : Fin n) : revExtend b f (row b i) = f i := by
  rw [revExtend, dite_eq_left (show (row b i).val < n from i.isLt)]
  rfl

theorem revExtend_rev_row (f : Fin n → Index b n) (i : Fin n) :
    revExtend b f (row b i).rev = (f i).rev := by
  rw [revExtend, dite_eq_right (rev_row_not_lt b i), dite_eq_left (rev_rev_row_lt b i)]
  congr 2
  apply Fin.ext
  show (row b i).rev.rev.val = i.val
  rw [Fin.rev_rev]
  rfl

theorem revExtend_middle (f : Fin n → Index b n) {x : Index b n} (h : ¬ x.val < n)
    (h' : ¬ x.rev.val < n) : revExtend b f x = x := by
  rw [revExtend, dite_eq_right h, dite_eq_right h']

theorem revExtend_rev (f : Fin n → Index b n) (x : Index b n) :
    revExtend b f x.rev = (revExtend b f x).rev := by
  rcases coord_cases b x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · rw [revExtend_rev_row, revExtend_row]
  · rw [Fin.rev_rev, revExtend_rev_row, revExtend_row, Fin.rev_rev]
  · rw [revExtend_middle b f h h', revExtend_middle b f h' (by rwa [Fin.rev_rev])]

theorem revExtend_comp (f g : Fin n → Index b n) (x : Index b n) :
    revExtend b f (revExtend b g x) = revExtend b (fun i => revExtend b f (g i)) x := by
  rcases coord_cases b x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · rw [revExtend_row, revExtend_row]
  · rw [revExtend_rev_row, revExtend_rev_row, revExtend_rev]
  · rw [revExtend_middle b g h h', revExtend_middle b f h h', revExtend_middle b _ h h']

theorem revExtend_row_eq (x : Index b n) : revExtend b (row b) x = x := by
  rcases coord_cases b x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · rw [revExtend_row]
  · rw [revExtend_rev_row]
  · rw [revExtend_middle b _ h h']

/-- The image of the `i`-th first coordinate under the signed permutation `(σ, ε)`: the
coordinate `σ i`, reversed when `ε i` holds. -/
def signedMap (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (i : Fin n) : Index b n :=
  if ε i then (row b (σ i)).rev else row b (σ i)

theorem revExtend_signedMap_symm (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (i : Fin n) :
    revExtend b (signedMap b σ.symm fun j => ε (σ.symm j)) (signedMap b σ ε i) = row b i := by
  unfold signedMap
  cases hε : ε i
  · simp only [Bool.false_eq_true, ↓reduceIte, revExtend_row, Equiv.symm_apply_apply, hε]
  · simp only [↓reduceIte, revExtend_rev_row, Equiv.symm_apply_apply, hε, Fin.rev_rev]

theorem revExtend_signedMap_symm' (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (j : Fin n) :
    revExtend b (signedMap b σ ε) (signedMap b σ.symm (fun j => ε (σ.symm j)) j) = row b j := by
  unfold signedMap
  cases hε : ε (σ.symm j)
  · simp only [Bool.false_eq_true, ↓reduceIte, revExtend_row, Equiv.apply_symm_apply, hε]
  · simp only [↓reduceIte, revExtend_rev_row, Equiv.apply_symm_apply, hε, Fin.rev_rev]

/-- The permutation of the coordinates of the split model induced by the signed permutation
`(σ, ε)` of the first `n` coordinates. -/
def signedPerm (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) : Equiv.Perm (Index b n) where
  toFun := revExtend b (signedMap b σ ε)
  invFun := revExtend b (signedMap b σ.symm fun j => ε (σ.symm j))
  left_inv x := by
    rw [revExtend_comp, funext (revExtend_signedMap_symm b σ ε), revExtend_row_eq]
  right_inv x := by
    rw [revExtend_comp, funext (revExtend_signedMap_symm' b σ ε), revExtend_row_eq]

theorem signedPerm_apply (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (x : Index b n) :
    signedPerm b σ ε x = revExtend b (signedMap b σ ε) x := rfl

theorem signedPerm_rev (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (x : Index b n) :
    signedPerm b σ ε x.rev = (signedPerm b σ ε x).rev :=
  revExtend_rev b _ x

/-- The torus element whose coordinates are permuted by `σ` and inverted where `ε` holds. -/
def signedTorus (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (t : Fin n → Fˣ) : Fin n → Fˣ :=
  fun i => if ε i then (t (σ i))⁻¹ else t (σ i)

theorem weight_signedTorus (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) (t : Fin n → Fˣ)
    (x : Index b n) : weight b x (signedTorus σ ε t) = weight b (signedPerm b σ ε x) t := by
  rw [signedPerm_apply]
  rcases coord_cases b x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · rw [weight_row_eq, revExtend_row, signedMap, signedTorus]
    cases hε : ε i <;> simp [weight_row_eq, weight_rev_row]
  · rw [weight_rev_row, revExtend_rev_row, weight_rev, signedMap, signedTorus]
    cases hε : ε i <;> simp [weight_row_eq, weight_rev_row]
  · rw [revExtend_middle b _ h h', weight_middle b _ h h', weight_middle b _ h h']

end Coordinates

/-! ### Monomial matrices -/

section Monomial

theorem monomial_mul_diagonal {R : Type*} [CommRing R] {N : ℕ} (σ : Equiv.Perm (Fin N))
    (c : Fin N → Rˣ) (d : Fin N → R) :
    (monomial σ c : Matrix (Fin N) (Fin N) R) * Matrix.diagonal d =
      Matrix.diagonal (fun x => d (σ.symm x)) * (monomial σ c : Matrix (Fin N) (Fin N) R) := by
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, monomial_apply]
  split_ifs with h
  · subst h
    rw [Equiv.symm_apply_apply, mul_comm]
  · simp

variable {n : ℕ} {F : Type u} [Field F]

theorem mem_points_of (b : Family) (g : GeneralLinear (size b n) F)
    (h₁ : (g : Mat b n F)ᵀ * gram b n F * g = gram b n F)
    (h₂ : b = .oddSO → (g : Mat b n F).det = 1) : g ∈ points b n F := by
  rw [SplitBC.points, Subgroup.mem_inf]
  refine ⟨h₁, ?_⟩
  by_cases hb : b = .oddSO
  · rw [ite_eq_left hb, MonoidHom.mem_ker, Units.ext_iff]
    exact h₂ hb
  · rw [ite_eq_right hb]
    exact Subgroup.mem_top _

/-- A coordinate permutation commuting with reversal has a monomial lift to the split
classical group. -/
theorem exists_monomial_mem (b : Family) (Q : Equiv.Perm (Index b n))
    (hQ : ∀ x, Q x.rev = (Q x).rev) : ∃ c : Index b n → Fˣ, monomial Q c ∈ points b n F := by
  cases b with
  | sp =>
    refine ⟨fun y => if y.val < n then 1 else if (Q y).val < n then -1 else 1, ?_⟩
    refine mem_points_of _ _ ?_ (fun h => by cases h)
    rw [gram_eq]
    refine monomial_transpose_mul_mul _ _ _ hQ fun y => ?_
    have hy : y.rev.val = size .sp n - (y.val + 1) := Fin.val_rev _
    have hq : (Q y).rev.val = size .sp n - ((Q y).val + 1) := Fin.val_rev _
    have hs : size .sp n = 2 * n := rfl
    have hyl := y.isLt
    have hql := (Q y).isLt
    simp only [gramSign, true_and, hQ]
    split_ifs <;> first | (exfalso; omega) | simp
  | oddSO =>
    let s : Fˣ := if Equiv.Perm.sign Q = 1 then 1 else -1
    have hs : (s : F) * s = 1 := by
      simp only [s]
      split_ifs <;> simp
    refine ⟨fun _ => s, mem_points_of _ _ ?_ fun _ => ?_⟩
    · rw [gram_eq]
      refine monomial_transpose_mul_mul _ _ _ hQ fun y => ?_
      simp only [gramSign, reduceCtorEq, false_and, ↓reduceIte, Units.val_one, mul_one]
      exact hs
    · rw [det_monomial, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change (((Equiv.Perm.sign Q : ℤˣ) : ℤ) : F) * (s : F) ^ (2 * n + 1) = 1
      rcases Int.units_eq_one_or (Equiv.Perm.sign Q) with h | h
      · have hs1 : s = 1 := ite_eq_left h
        rw [hs1, h]
        simp
      · have hs1 : s = -1 := ite_eq_right (by rw [h]; decide)
        rw [hs1, h]
        simp [pow_succ, pow_mul]

end Monomial

/-! ### Characters of the torus and the Weyl relation -/

/-- `n`-tuples of continuous characters of `ℂˣ`, the characters of the diagonal torus
`(ℂˣ)ⁿ` of the complex classical groups of rank `n`. -/
abbrev TorusCharacter (n : ℕ) := Fin n → (ComplexWeil →ₜ* ℂˣ)

variable {n : ℕ}

/-- Every coordinate character takes values of absolute value one. -/
def IsUnitary (χ : TorusCharacter n) : Prop := ∀ i z, ‖((χ i z : ℂˣ) : ℂ)‖ = 1

/-- `χ'` is obtained from `χ` by the signed permutation `(σ, ε)`: the hyperoctahedral Weyl
group of `Sp_{2n}`, `SO_{2n+1}` and (with all sign patterns) of `O_{2n}`. -/
def WeylRelated (χ χ' : TorusCharacter n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    ∀ i z, χ' i z = if ε i then (χ (σ i) z)⁻¹ else χ (σ i) z

/-- The Weyl relation of `SO_{2n}`: signed permutations with an even number of inversions. -/
def EvenWeylRelated (χ χ' : TorusCharacter n) : Prop :=
  ∃ (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool),
    Even (Finset.univ.filter fun i => ε i = true).card ∧
      ∀ i z, χ' i z = if ε i then (χ (σ i) z)⁻¹ else χ (σ i) z

/-- The values of all coordinate characters at once. -/
def torusValue (χ : TorusCharacter n) : ComplexWeil →* (Fin n → ℂˣ) where
  toFun z i := χ i z
  map_one' := by
    funext i
    exact map_one (χ i)
  map_mul' z w := by
    funext i
    exact map_mul (χ i) z w

@[simp]
theorem torusValue_apply (χ : TorusCharacter n) (z : ComplexWeil) (i : Fin n) :
    torusValue χ z i = χ i z := rfl

theorem torusValue_signed {χ χ' : TorusCharacter n} {σ : Equiv.Perm (Fin n)}
    {ε : Fin n → Bool} (h : ∀ i z, χ' i z = if ε i then (χ (σ i) z)⁻¹ else χ (σ i) z)
    (z : ComplexWeil) : torusValue χ' z = signedTorus σ ε (torusValue χ z) := by
  funext i
  exact h i z

/-! ### Conjugacy and boundedness of homomorphisms into matrix groups -/

/-- `φ'` is the conjugate of `φ` by an element of `K`. For `K` the dual group itself this is
dual conjugacy; for `K = O_{2m+2}(ℂ)` and the dual group `SO_{2m+2}(ℂ)` it is the outer
orbit. -/
def ConjugateIn {N : ℕ} (K : Subgroup (GeneralLinear N ℂ)) {H : Subgroup (GeneralLinear N ℂ)}
    (φ φ' : ComplexWeil →* H) : Prop :=
  ∃ g ∈ K, ∀ z, (φ' z : GeneralLinear N ℂ) = g * φ z * g⁻¹

/-- The image consists of matrices with uniformly bounded entries. -/
def IsBoundedParameter {N : ℕ} {H : Subgroup (GeneralLinear N ℂ)} (φ : ComplexWeil →* H) :
    Prop :=
  ∃ C : ℝ, ∀ z i j, ‖((φ z : GeneralLinear N ℂ) : Matrix (Fin N) (Fin N) ℂ) i j‖ ≤ C

theorem conjugateIn_of_semiconj {N : ℕ} {K H : Subgroup (GeneralLinear N ℂ)}
    {φ φ' : ComplexWeil →* H} {g : GeneralLinear N ℂ} (hg : g ∈ K)
    (h : ∀ z, g * (φ' z : GeneralLinear N ℂ) = φ z * g) : ConjugateIn K φ φ' := by
  refine ⟨g⁻¹, K.inv_mem hg, fun z => ?_⟩
  rw [inv_inv, mul_assoc, ← h z, ← mul_assoc, inv_mul_cancel, one_mul]

/-! ### The split Sp and odd SO models -/

section BC

/-- The diagonal torus homomorphism `z ↦ diag(χ₁(z), …, χₙ(z), [1], χₙ(z)⁻¹, …, χ₁(z)⁻¹)`
into the split model `points b n ℂ`. -/
def bcParameter (b : Family) (χ : TorusCharacter n) : ComplexWeil →* points b n ℂ :=
  ((diagonal b).comp (torusValue χ)).codRestrict (points b n ℂ)
    fun _ => (torusStatement.{0} ℂ b n).2.1 _

theorem coe_bcParameter (b : Family) (χ : TorusCharacter n) (z : ComplexWeil) :
    (bcParameter b χ z : GeneralLinear (size b n) ℂ) = diagonal b (torusValue χ z) := rfl

theorem bcParameter_apply (b : Family) (χ : TorusCharacter n) (z : ComplexWeil)
    (x y : Index b n) :
    ((bcParameter b χ z : GeneralLinear (size b n) ℂ) : Mat b n ℂ) x y =
      if x = y then (weight b x (torusValue χ z) : ℂ) else 0 := by
  rw [coe_bcParameter]
  exact Matrix.diagonal_apply _ _ _

/-- A signed permutation of the first coordinates is realized by conjugation in the split
model. -/
theorem exists_semiconj_signed (b : Family) (σ : Equiv.Perm (Fin n)) (ε : Fin n → Bool) :
    ∃ g ∈ points b n ℂ, ∀ t : Fin n → ℂˣ,
      g * diagonal b (signedTorus σ ε t) = diagonal b t * g := by
  obtain ⟨c, hc⟩ := exists_monomial_mem (F := ℂ) b (signedPerm b σ ε) (signedPerm_rev b σ ε)
  refine ⟨_, hc, fun t => Units.ext ?_⟩
  change (monomial (signedPerm b σ ε) c : Mat b n ℂ) *
      Matrix.diagonal (fun x => (weight b x (signedTorus σ ε t) : ℂ)) =
    Matrix.diagonal (fun x => (weight b x t : ℂ)) * (monomial (signedPerm b σ ε) c : Mat b n ℂ)
  rw [monomial_mul_diagonal]
  congr 2
  funext x
  rw [weight_signedTorus, Equiv.apply_symm_apply]

/-- Weyl-related characters give parameters conjugate in the split model. -/
theorem bcParameter_conjugate (b : Family) {χ χ' : TorusCharacter n} (h : WeylRelated χ χ') :
    ConjugateIn (points b n ℂ) (bcParameter b χ) (bcParameter b χ') := by
  obtain ⟨σ, ε, hχ⟩ := h
  obtain ⟨g, hg, hs⟩ := exists_semiconj_signed b σ ε
  refine conjugateIn_of_semiconj hg fun z => ?_
  rw [coe_bcParameter, coe_bcParameter, torusValue_signed hχ]
  exact hs _

end BC

/-! ### Continuity and boundedness of the diagonal homomorphisms -/

section Diagonal

variable (b : Family)

theorem continuous_weight_torusValue (χ : TorusCharacter n) (x : Index b n) :
    Continuous fun z => (weight b x (torusValue χ z) : ℂ) := by
  rcases coord_cases b x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
  · simp only [weight_row_eq, torusValue_apply]
    exact Units.continuous_val.comp (map_continuous (χ i))
  · simp only [weight_rev_row, torusValue_apply]
    exact Units.continuous_coe_inv.comp (map_continuous (χ i))
  · simp only [weight_middle b _ h h', Units.val_one]
    exact continuous_const

theorem continuous_diagonal_torusValue (χ : TorusCharacter n) :
    Continuous fun z => diagonal b (torusValue χ z) := by
  have h₁ : Continuous fun z => ((diagonal b (torusValue χ z) : GeneralLinear (size b n) ℂ) :
      Mat b n ℂ) :=
    Continuous.matrix_diagonal (continuous_pi fun x => continuous_weight_torusValue b χ x)
  refine Units.continuous_iff.mpr ⟨h₁, ?_⟩
  have h₂ : (fun z : ComplexWeil => (((diagonal b (torusValue χ z))⁻¹ :
      GeneralLinear (size b n) ℂ) : Mat b n ℂ)) =
      fun z => ((diagonal b (torusValue χ z⁻¹) : GeneralLinear (size b n) ℂ) : Mat b n ℂ) := by
    funext z
    rw [map_inv, map_inv]
  rw [h₂]
  exact h₁.comp continuous_inv

/-- On the diagonal homomorphism the entries are bounded exactly when the characters are
unitary. -/
theorem bounded_diagonal_torusValue_iff (χ : TorusCharacter n) :
    (∃ C : ℝ, ∀ z x y, ‖((diagonal b (torusValue χ z) : GeneralLinear (size b n) ℂ) :
      Mat b n ℂ) x y‖ ≤ C) ↔ IsUnitary χ := by
  constructor
  · rintro ⟨C, hC⟩ i z
    have hle : ∀ w : ComplexWeil, ‖((χ i w : ℂˣ) : ℂ)‖ ≤ C := fun w => by
      have h := hC w (row b i) (row b i)
      change ‖Matrix.diagonal (fun x => (weight b x (torusValue χ w) : ℂ)) (row b i) (row b i)‖
        ≤ C at h
      rwa [Matrix.diagonal_apply_eq, weight_row_eq, torusValue_apply] at h
    have hr0 : 0 < ‖((χ i z : ℂˣ) : ℂ)‖ := norm_pos_iff.mpr (χ i z).ne_zero
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (one_lt_inv_iff₀.mpr ⟨hr0, hlt⟩)
      have h := hle (z⁻¹ ^ k)
      rw [map_pow, map_inv, Units.val_pow_eq_pow_val, norm_pow, Units.val_inv_eq_inv_val,
        norm_inv] at h
      linarith
    · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hgt
      have h := hle (z ^ k)
      rw [map_pow, Units.val_pow_eq_pow_val, norm_pow] at h
      linarith
  · intro hχ
    refine ⟨1, fun z x y => ?_⟩
    change ‖Matrix.diagonal (fun x => (weight b x (torusValue χ z) : ℂ)) x y‖ ≤ 1
    rw [Matrix.diagonal_apply]
    split_ifs
    · rcases coord_cases b x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
      · rw [weight_row_eq, torusValue_apply, hχ i z]
      · rw [weight_rev_row, torusValue_apply, Units.val_inv_eq_inv_val, norm_inv, hχ i z, inv_one]
      · rw [weight_middle b _ h h', Units.val_one, norm_one]
    · rw [norm_zero]
      exact zero_le_one

theorem continuous_bcParameter (χ : TorusCharacter n) : Continuous (bcParameter b χ) :=
  (continuous_diagonal_torusValue b χ).subtype_mk _

theorem isBoundedParameter_bcParameter_iff (χ : TorusCharacter n) :
    IsBoundedParameter (bcParameter b χ) ↔ IsUnitary χ :=
  bounded_diagonal_torusValue_iff b χ

end Diagonal

/-! ### Duality between `Sp_{2n}` and `SO_{2n+1}` -/

/-- The split model of the dual group: `SO_{2n+1}(ℂ)` for `Sp_{2n}` and `Sp_{2n}(ℂ)` for
`SO_{2n+1}`. -/
def dualFamily : Family → Family
  | .sp => .oddSO
  | .oddSO => .sp

/-- The torus parameter of a character of the diagonal torus of `bcComplex b n`, with values in
the dual group. -/
abbrev dualParameter (b : Family) (χ : TorusCharacter n) :
    ComplexWeil →* points (dualFamily b) n ℂ :=
  bcParameter (dualFamily b) χ

/-! ### The split even orthogonal model -/

section Even

variable (m : ℕ)

/-- The antidiagonal matrix of ones of size `2m+2`. -/
def evenForm : Mat .sp (m + 1) ℂ := Matrix.of fun x y => if y = x.rev then 1 else 0

/-- The split form of `SO_{2m+2}` is the antidiagonal matrix of ones. -/
theorem evenGram_eq : ((evenGram m true ℂ : GeneralLinear (size .sp (m + 1)) ℂ) :
    Mat .sp (m + 1) ℂ) = evenForm m := by
  ext x y
  simp only [evenGram, evenForm, ↓reduceIte, monomial_apply, Matrix.of_apply, Fin.revPerm_apply,
    Pi.one_apply, Units.val_one]
  by_cases h : y = x.rev
  · subst h
    simp
  · have h' : x ≠ y.rev := fun h' => h (by rw [h', Fin.rev_rev])
    simp [h, h']

theorem mem_evenO_of (g : GeneralLinear (size .sp (m + 1)) ℂ)
    (h₁ : (g : Mat .sp (m + 1) ℂ)ᵀ * evenForm m * (g : Mat .sp (m + 1) ℂ) = evenForm m) :
    g ∈ evenO m true ℂ := by
  rw [mem_isometries, evenGram_eq]
  exact h₁

theorem mem_evenSO_of (g : GeneralLinear (size .sp (m + 1)) ℂ)
    (h₁ : (g : Mat .sp (m + 1) ℂ)ᵀ * evenForm m * (g : Mat .sp (m + 1) ℂ) = evenForm m)
    (h₂ : (g : Mat .sp (m + 1) ℂ).det = 1) : g ∈ evenSO m true ℂ := by
  refine Subgroup.mem_inf.mpr ⟨mem_evenO_of m g h₁, ?_⟩
  rw [MonoidHom.mem_ker, Units.ext_iff]
  exact h₂

/-- The diagonal torus `diag(t₁, …, t_{m+1}, t_{m+1}⁻¹, …, t₁⁻¹)` of `SO_{2m+2}(ℂ)`. -/
theorem diagonal_mem_evenSO (t : Fin (m + 1) → ℂˣ) : diagonal .sp t ∈ evenSO m true ℂ := by
  apply mem_evenSO_of
  · change (Matrix.diagonal fun x => (weight .sp x t : ℂ))ᵀ * _ *
      Matrix.diagonal (fun x => (weight .sp x t : ℂ)) = _
    rw [Matrix.diagonal_transpose]
    ext x y
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, evenForm, Matrix.of_apply]
    by_cases h : y = x.rev
    · subst h
      rw [ite_eq_left rfl, mul_one, weight_rev, Units.mul_inv]
    · rw [ite_eq_right h]
      simp
  · change (Matrix.diagonal fun x => (weight .sp x t : ℂ)).det = 1
    rw [Matrix.det_diagonal]
    refine Finset.prod_involution (fun x _ => x.rev) (fun x _ => ?_) (fun x _ _ => ?_)
      (fun x _ => Finset.mem_univ _) (fun x _ => Fin.rev_rev x)
    · rw [weight_rev, Units.mul_inv]
    · intro hx
      have h1 : x.rev.val = size .sp (m + 1) - (x.val + 1) := Fin.val_rev _
      have h2 : size .sp (m + 1) = 2 * (m + 1) := rfl
      have h3 := congrArg Fin.val hx
      have h4 := x.isLt
      omega

/-- The diagonal torus homomorphism into `SO_{2m+2}(ℂ)`, the dual group of `SO_{2m+2}`. -/
def evenParameter (χ : TorusCharacter (m + 1)) : ComplexWeil →* evenSO m true ℂ :=
  ((diagonal .sp).comp (torusValue χ)).codRestrict (evenSO m true ℂ)
    fun _ => diagonal_mem_evenSO m _

theorem coe_evenParameter (χ : TorusCharacter (m + 1)) (z : ComplexWeil) :
    (evenParameter m χ z : GeneralLinear (size .sp (m + 1)) ℂ) =
      diagonal .sp (torusValue χ z) := rfl

theorem continuous_evenParameter (χ : TorusCharacter (m + 1)) :
    Continuous (evenParameter m χ) :=
  (continuous_diagonal_torusValue .sp χ).subtype_mk _

theorem isBoundedParameter_evenParameter_iff (χ : TorusCharacter (m + 1)) :
    IsBoundedParameter (evenParameter m χ) ↔ IsUnitary χ :=
  bounded_diagonal_torusValue_iff .sp χ

/-- The coordinates of the symplectic-size model as pairs: a first coordinate, and whether it
is reversed. -/
def toPair {k : ℕ} (x : Index .sp k) : Fin k × Bool :=
  if h : x.val < k then (⟨x.val, h⟩, false)
  else (⟨x.rev.val, by
    by_contra h'
    exact sp_not_middle x h h'⟩, true)

theorem toPair_row {k : ℕ} (i : Fin k) : toPair (row .sp i) = (i, false) := by
  rw [toPair, dite_eq_left (show (row .sp i).val < k from i.isLt)]
  rfl

theorem toPair_rev_row {k : ℕ} (i : Fin k) : toPair (row .sp i).rev = (i, true) := by
  rw [toPair, dite_eq_right (rev_row_not_lt .sp i)]
  congr 1
  apply Fin.ext
  show (row .sp i).rev.rev.val = i.val
  rw [Fin.rev_rev]
  rfl

/-- `toPair` as an equivalence. -/
def pairCoord (k : ℕ) : Index .sp k ≃ Fin k × Bool where
  toFun := toPair
  invFun p := if p.2 then (row .sp p.1).rev else row .sp p.1
  left_inv x := by
    rcases coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
    · simp only [toPair_row, Bool.false_eq_true, ↓reduceIte]
    · simp only [toPair_rev_row, ↓reduceIte]
    · exact (sp_not_middle x h h').elim
  right_inv p := by
    rcases p with ⟨i, _ | _⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, toPair_row]
    · simp only [↓reduceIte, toPair_rev_row]

/-- The sign of a signed permutation of the `2k` coordinates is `(-1)` to the number of
inversions. -/
theorem sign_signedPerm_sp {k : ℕ} (σ : Equiv.Perm (Fin k)) (ε : Fin k → Bool) :
    Equiv.Perm.sign (signedPerm .sp σ ε) = (-1) ^ (Finset.univ.filter fun i => ε i = true).card := by
  rw [Equiv.Perm.sign_eq_sign_of_equiv (signedPerm .sp σ ε)
    (Equiv.prodCongrLeft (fun _ : Bool => σ) *
      Equiv.prodCongrRight (fun i => if ε i then Equiv.swap false true else Equiv.refl Bool))
    (pairCoord k) ?_]
  · rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_prodCongrLeft, Equiv.Perm.sign_prodCongrRight,
      Fintype.prod_bool, Int.units_mul_self, one_mul]
    have h : ∀ i, Equiv.Perm.sign (if ε i = true then Equiv.swap false true else Equiv.refl Bool)
        = if ε i = true then -1 else 1 := fun i => by
      split_ifs
      · exact Equiv.Perm.sign_swap (by decide)
      · exact Equiv.Perm.sign_refl
    simp_rw [h]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  · intro x
    rcases coord_cases .sp x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h, h'⟩
    · rw [signedPerm_apply, revExtend_row, signedMap]
      change toPair _ = _
      cases hε : ε i <;>
        simp [hε, toPair_row, toPair_rev_row, pairCoord, Equiv.prodCongrLeft_apply,
          Equiv.prodCongrRight_apply]
    · rw [signedPerm_apply, revExtend_rev_row, signedMap]
      change toPair _ = _
      cases hε : ε i <;>
        simp [hε, toPair_row, toPair_rev_row, pairCoord, Equiv.prodCongrLeft_apply,
          Equiv.prodCongrRight_apply]
    · exact (sp_not_middle x h h').elim

/-- A signed permutation of the coordinates is realized by conjugation in `O_{2m+2}(ℂ)`, and in
`SO_{2m+2}(ℂ)` when the number of inversions is even. -/
theorem exists_even_semiconj (σ : Equiv.Perm (Fin (m + 1))) (ε : Fin (m + 1) → Bool) :
    ∃ g ∈ evenO m true ℂ,
      (Even (Finset.univ.filter fun i => ε i = true).card → g ∈ evenSO m true ℂ) ∧
      ∀ t : Fin (m + 1) → ℂˣ, g * diagonal .sp (signedTorus σ ε t) = diagonal .sp t * g := by
  have hJ : (monomial (signedPerm .sp σ ε) (1 : Index .sp (m + 1) → ℂˣ) : Mat .sp (m + 1) ℂ)ᵀ *
      evenForm m *
      (monomial (signedPerm .sp σ ε) (1 : Index .sp (m + 1) → ℂˣ) : Mat .sp (m + 1) ℂ) =
      evenForm m :=
    monomial_transpose_mul_mul _ _ (fun _ => (1 : ℂ)) (signedPerm_rev .sp σ ε) fun _ => by simp
  refine ⟨_, mem_evenO_of m _ hJ, fun he => mem_evenSO_of m _ hJ ?_, fun t => Units.ext ?_⟩
  · rw [det_monomial, sign_signedPerm_sp, he.neg_one_pow]
    simp
  · change (monomial (signedPerm .sp σ ε) (1 : Index .sp (m + 1) → ℂˣ) : Mat .sp (m + 1) ℂ) *
        Matrix.diagonal (fun x => (weight .sp x (signedTorus σ ε t) : ℂ)) =
      Matrix.diagonal (fun x => (weight .sp x t : ℂ)) *
        (monomial (signedPerm .sp σ ε) (1 : Index .sp (m + 1) → ℂˣ) : Mat .sp (m + 1) ℂ)
    rw [monomial_mul_diagonal]
    congr 2
    funext x
    rw [weight_signedTorus, Equiv.apply_symm_apply]

/-- Weyl-related characters give parameters conjugate under `O_{2m+2}(ℂ)`: the outer orbit. -/
theorem evenParameter_conjugate_orthogonal {χ χ' : TorusCharacter (m + 1)}
    (h : WeylRelated χ χ') : ConjugateIn (evenO m true ℂ) (evenParameter m χ) (evenParameter m χ') := by
  obtain ⟨σ, ε, hχ⟩ := h
  obtain ⟨g, hg, -, hs⟩ := exists_even_semiconj m σ ε
  refine conjugateIn_of_semiconj hg fun z => ?_
  rw [coe_evenParameter, coe_evenParameter, torusValue_signed hχ]
  exact hs _

/-- Characters related by the Weyl group of `SO_{2m+2}` give parameters conjugate in
`SO_{2m+2}(ℂ)`. -/
theorem evenParameter_conjugate {χ χ' : TorusCharacter (m + 1)} (h : EvenWeylRelated χ χ') :
    ConjugateIn (evenSO m true ℂ) (evenParameter m χ) (evenParameter m χ') := by
  obtain ⟨σ, ε, he, hχ⟩ := h
  obtain ⟨g, -, hg, hs⟩ := exists_even_semiconj m σ ε
  refine conjugateIn_of_semiconj (hg he) fun z => ?_
  rw [coe_evenParameter, coe_evenParameter, torusValue_signed hχ]
  exact hs _

end Even

end Langlands.Endoscopy.GenericIntertwining.ComplexClassical
