import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryComplexLieAlgebra
import Langlands.Representation.RealReductive.Bridge.HarrisMatrixCompactHighestWeight
import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.HarishChandraParameter

/-! # The diagonal compact Cartan subalgebra of `U(n - 1, 1)` and its roots

For `R₀ = (clozelNoncompactUnitary n).zeroReductive _`, the diagonal matrices in the real Lie
algebra `𝔤₀ = 𝔲(n - 1, 1)` form a compact Cartan subalgebra `𝔱`. Its elements are the
`diag(i t₁, …, i tₙ)` with `t` real. Every real-linear form on `𝔱` is `X ↦ Σ_a w_a X_aa` for a
unique `w : Fin n → ℂ`. The roots of `𝔱` are the forms `e_a - e_b`, `a ≠ b`, with root space
spanned by the matrix unit `E_ab` under `harrisZeroLieEquiv n`. Such a root is compact exactly
when `E_ab` commutes with the signature matrix.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

local notation "𝕄" => Unit → Matrix (Fin n) (Fin n) ℂ
local notation "R₀" => (clozelNoncompactUnitary n).zeroReductive
  (clozelNoncompactUnitary_isInnerType n)
local notation "σ" => harrisArchimedeanInvolution n Unit ()
local notation "J" => signatureMatrix n (n - 1)
local notation "𝔨" => harrisUnitaryCompactLie n Unit ()

/-- Diagonal matrices commute. -/
theorem Matrix.IsDiag.commute' {m : Type*} [Fintype m] [DecidableEq m] {A B : Matrix m m ℂ}
    (hA : A.IsDiag) (hB : B.IsDiag) : A * B = B * A := by
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  exact mul_comm _ _

/-- **The diagonal Cartan subalgebra** `𝔱` of `𝔲(n - 1, 1)`: the elements of the real Lie
algebra of `⁰G` whose matrix is diagonal. -/
def harrisDiagonalCartan : LieSubalgebra ℝ (R₀).lieAlgebra where
  carrier := {X | ((X : 𝕄) ()).IsDiag}
  add_mem' {X Y} hX hY := by
    change ((X : 𝕄) () + (Y : 𝕄) ()).IsDiag
    exact Matrix.IsDiag.add hX hY
  zero_mem' := Matrix.isDiag_zero
  smul_mem' c X hX := by
    change (c • (X : 𝕄) ()).IsDiag
    exact Matrix.IsDiag.smul c hX
  lie_mem' {X Y} hX hY := by
    change ((X : 𝕄) () * (Y : 𝕄) () - (Y : 𝕄) () * (X : 𝕄) ()).IsDiag
    rw [Matrix.IsDiag.commute' hX hY, sub_self]
    exact Matrix.isDiag_zero

local notation "𝔱" => harrisDiagonalCartan n

theorem mem_harrisDiagonalCartan {X : (R₀).lieAlgebra} :
    X ∈ 𝔱 ↔ ((X : 𝕄) ()).IsDiag :=
  Iff.rfl

/-- The matrix of an element of `𝔱`. -/
abbrev harrisDiagonalMatrix (X : 𝔱) : Matrix (Fin n) (Fin n) ℂ :=
  ((X : (R₀).lieAlgebra) : 𝕄) ()

theorem isDiag_harrisDiagonalMatrix (X : 𝔱) : (harrisDiagonalMatrix n X).IsDiag :=
  X.2

/-- The diagonal entries of a matrix in `𝔲(n - 1, 1)` are purely imaginary. -/
theorem re_zeroReductive_lieAlgebra_diag (X : (R₀).lieAlgebra) (a : Fin n) :
    ((X : 𝕄) () a a).re = 0 := by
  have hσ := congrFun ((mem_zeroReductive_lieAlgebra_iff_sigma n _).mp X.2) ()
  rw [harrisArchimedeanInvolution_apply_self, Pi.neg_apply] at hσ
  have h := congrFun (congrFun hσ a) a
  have hs : J a a * J a a = 1 := by
    have := congrFun (congrFun (signatureMatrix_sq n (n - 1)) a) a
    rwa [Matrix.mul_apply, Finset.sum_eq_single a (fun b _ hb => by
      simp [signatureMatrix, Matrix.diagonal_apply_ne _ hb]) (by simp),
      Matrix.one_apply_eq] at this
  simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply,
    Matrix.neg_apply] at h
  simp only [signatureMatrix, Matrix.diagonal_apply_eq] at hs
  have h' : star ((X : 𝕄) () a a) = -((X : 𝕄) () a a) := by
    rw [← h]
    linear_combination (-(star ((X : 𝕄) () a a))) * hs
  have := congrArg Complex.re h'
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at this
  linarith

/-- The element `diag(i t₁, …, i tₙ)` of `𝔲(n - 1, 1)`. -/
def harrisDiagonalLie (t : Fin n → ℝ) : (R₀).lieAlgebra :=
  ⟨fun _ => Matrix.diagonal fun a => Complex.I * t a, by
    rw [mem_zeroReductive_lieAlgebra_iff_sigma]
    funext u
    rw [harrisArchimedeanInvolution_apply_self, Pi.neg_apply]
    ext a b
    by_cases hab : a = b
    · subst b
      simp only [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply,
        Matrix.diagonal_apply_eq, Matrix.neg_apply, Complex.star_def, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
      split_ifs <;> ring
    · simp [signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.star_apply,
        Matrix.diagonal_apply_ne _ hab, Matrix.diagonal_apply_ne _ (Ne.symm hab)]⟩

/-- The elements `diag(i t)` of `𝔱`, as a real-linear map from `ℝⁿ`. -/
def harrisDiagonalElement : (Fin n → ℝ) →ₗ[ℝ] 𝔱 where
  toFun t := ⟨harrisDiagonalLie n t, Matrix.isDiag_diagonal _⟩
  map_add' s t := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change Matrix.diagonal (fun a => Complex.I * ((s + t) a : ℝ)) =
      Matrix.diagonal (fun a => Complex.I * s a) + Matrix.diagonal (fun a => Complex.I * t a)
    rw [Matrix.diagonal_add]
    congr 1
    funext a
    simp only [Pi.add_apply, Complex.ofReal_add]
    ring
  map_smul' c t := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change Matrix.diagonal (fun a => Complex.I * ((c • t) a : ℝ)) =
      c • Matrix.diagonal (fun a => Complex.I * t a)
    rw [← Matrix.diagonal_smul]
    congr 1
    funext a
    simp [Complex.real_smul]
    ring

theorem harrisDiagonalMatrix_element (t : Fin n → ℝ) :
    harrisDiagonalMatrix n (harrisDiagonalElement n t) =
      Matrix.diagonal fun a => Complex.I * t a :=
  rfl

/-- Every element of `𝔱` is `diag(i t)` with `t_a = Im X_aa`. -/
theorem harrisDiagonalElement_im (X : 𝔱) :
    harrisDiagonalElement n (fun a => (harrisDiagonalMatrix n X a a).im) = X := by
  apply Subtype.ext
  apply Subtype.ext
  funext u
  change Matrix.diagonal (fun a => Complex.I * ((harrisDiagonalMatrix n X a a).im : ℂ)) =
    harrisDiagonalMatrix n X
  conv_rhs => rw [← (isDiag_harrisDiagonalMatrix n X).diagonal_diag]
  congr 1
  funext a
  apply Complex.ext
  · simp [re_zeroReductive_lieAlgebra_diag n (X : (R₀).lieAlgebra) a]
  · simp

/-- `𝔱` is abelian. -/
instance : IsLieAbelian 𝔱 where
  trivial X Y := by
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change harrisDiagonalMatrix n X * harrisDiagonalMatrix n Y -
      harrisDiagonalMatrix n Y * harrisDiagonalMatrix n X = 0
    rw [Matrix.IsDiag.commute' (isDiag_harrisDiagonalMatrix n X)
      (isDiag_harrisDiagonalMatrix n Y), sub_self]

/-- `𝔱` is self-normalizing: an element normalizing `𝔱` commutes with `diag(i, 2i, …)` up to
`𝔱`, so its off-diagonal entries vanish. -/
theorem harrisDiagonalCartan_normalizer : (𝔱).normalizer = 𝔱 := by
  refine le_antisymm (fun X hX => ?_) (𝔱).le_normalizer
  rw [LieSubalgebra.mem_normalizer_iff] at hX
  let D := harrisDiagonalElement n (fun a => (a : ℝ))
  have hD := hX (D : (R₀).lieAlgebra) D.2
  rw [mem_harrisDiagonalCartan] at hD ⊢
  intro a b hab
  have h := hD hab
  change ((X : 𝕄) () * Matrix.diagonal (fun c : Fin n => Complex.I * ((c : ℕ) : ℝ)) -
    Matrix.diagonal (fun c : Fin n => Complex.I * ((c : ℕ) : ℝ)) * (X : 𝕄) ()) a b = 0 at h
  rw [Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hne : Complex.I * ((b : ℕ) : ℝ) - Complex.I * ((a : ℕ) : ℝ) ≠ 0 := by
    rw [← mul_sub, mul_ne_zero_iff]
    refine ⟨Complex.I_ne_zero, ?_⟩
    rw [sub_ne_zero]
    intro h'
    apply hab
    have := congrArg Complex.re h'
    simp only [Complex.ofReal_natCast] at this
    exact Fin.ext (by exact_mod_cast this.symm)
  have h2 : (X : 𝕄) () a b *
      (Complex.I * ((b : ℕ) : ℝ) - Complex.I * ((a : ℕ) : ℝ)) = 0 := by
    rw [mul_sub]
    linear_combination h
  exact (mul_eq_zero.mp h2).resolve_right hne

/-- **`𝔱` is a compact Cartan subalgebra of `U(n - 1, 1)`.** -/
theorem isCompactCartan_harrisDiagonalCartan : (R₀).IsCompactCartan 𝔱 := by
  refine ⟨⟨inferInstance, harrisDiagonalCartan_normalizer n⟩, fun X hX => ?_⟩
  rw [mem_realKAlgebra_iff_mem_compactLie, mem_harrisUnitaryCompactLie_iff]
  exact Matrix.IsDiag.commute' hX (Matrix.isDiag_diagonal _)

/-! ## Forms on `𝔱` -/

theorem harrisDiagonalMatrix_add (X Y : 𝔱) :
    harrisDiagonalMatrix n (X + Y) = harrisDiagonalMatrix n X + harrisDiagonalMatrix n Y :=
  rfl

theorem harrisDiagonalMatrix_smul (c : ℝ) (X : 𝔱) :
    harrisDiagonalMatrix n (c • X) = c • harrisDiagonalMatrix n X :=
  rfl

/-- The diagonal entries of `diag(i e_r)`. -/
theorem harrisDiagonalMatrix_single (r p : Fin n) :
    harrisDiagonalMatrix n (harrisDiagonalElement n (Pi.single r 1)) p p =
      if p = r then Complex.I else 0 := by
  rw [harrisDiagonalMatrix_element, Matrix.diagonal_apply_eq]
  by_cases h : p = r
  · subst h
    simp
  · simp [h]

/-- **The real-linear form `X ↦ Σ_a w_a X_aa`** on `𝔱`, depending complex-linearly on
`w ∈ ℂⁿ`. -/
def harrisDiagonalForm : (Fin n → ℂ) →ₗ[ℂ] (𝔱 →ₗ[ℝ] ℂ) where
  toFun w :=
    { toFun := fun X => ∑ a, w a * harrisDiagonalMatrix n X a a
      map_add' := fun X Y => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [harrisDiagonalMatrix_add, Matrix.add_apply, mul_add]
      map_smul' := fun c X => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [harrisDiagonalMatrix_smul, Matrix.smul_apply, Complex.real_smul, Complex.real_smul]
        ring }
  map_add' w w' := by
    ext X
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c w := by
    ext X
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem harrisDiagonalForm_apply (w : Fin n → ℂ) (X : 𝔱) :
    harrisDiagonalForm n w X = ∑ a, w a * harrisDiagonalMatrix n X a a :=
  rfl

theorem harrisDiagonalForm_element (w : Fin n → ℂ) (t : Fin n → ℝ) :
    harrisDiagonalForm n w (harrisDiagonalElement n t) = ∑ a, w a * (Complex.I * t a) := by
  simp only [harrisDiagonalForm_apply, harrisDiagonalMatrix_element, Matrix.diagonal_apply_eq]

/-- Every real-linear form on `𝔱` is a diagonal form, with coefficients
`w_a = -i ν(diag(i e_a))`. -/
theorem eq_harrisDiagonalForm (ν : 𝔱 →ₗ[ℝ] ℂ) :
    ν = harrisDiagonalForm n
      (fun a => -Complex.I * ν (harrisDiagonalElement n (Pi.single a 1))) := by
  suffices h : ν ∘ₗ harrisDiagonalElement n =
      harrisDiagonalForm n (fun a => -Complex.I * ν (harrisDiagonalElement n (Pi.single a 1)))
        ∘ₗ harrisDiagonalElement n by
    ext X
    rw [← harrisDiagonalElement_im n X]
    exact LinearMap.congr_fun h _
  refine (Pi.basisFun ℝ (Fin n)).ext fun a => ?_
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, harrisDiagonalForm_element]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp only [Pi.single_eq_same, Complex.ofReal_one, mul_one]
  linear_combination ν (harrisDiagonalElement n (Pi.single a 1)) * Complex.I_sq

/-! ## Roots -/

/-- **The form `e_a - e_b`** on `𝔱`: `X ↦ X_aa - X_bb`. -/
def harrisDiagonalRoot (a b : Fin n) : 𝔱 →ₗ[ℝ] ℂ :=
  harrisDiagonalForm n (Pi.single a 1 - Pi.single b 1)

theorem harrisDiagonalRoot_apply (a b : Fin n) (X : 𝔱) :
    harrisDiagonalRoot n a b X = harrisDiagonalMatrix n X a a - harrisDiagonalMatrix n X b b := by
  simp only [harrisDiagonalRoot, harrisDiagonalForm_apply, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem harrisDiagonalRoot_single (a b r : Fin n) :
    harrisDiagonalRoot n a b (harrisDiagonalElement n (Pi.single r 1)) =
      (if a = r then Complex.I else 0) - (if b = r then Complex.I else 0) := by
  rw [harrisDiagonalRoot_apply, harrisDiagonalMatrix_single, harrisDiagonalMatrix_single]

theorem harrisDiagonalRoot_ne_zero {a b : Fin n} (hab : a ≠ b) : harrisDiagonalRoot n a b ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (harrisDiagonalElement n (Pi.single a 1))
  rw [harrisDiagonalRoot_single, LinearMap.zero_apply] at this
  simp [Ne.symm hab, Complex.I_ne_zero] at this

theorem harrisDiagonalRoot_self (a : Fin n) : harrisDiagonalRoot n a a = 0 := by
  ext X
  rw [harrisDiagonalRoot_apply, sub_self, LinearMap.zero_apply]

/-- The forms `e_a - e_b`, `a ≠ b`, are pairwise distinct. -/
theorem harrisDiagonalRoot_inj {a b p q : Fin n} (hab : a ≠ b)
    (h : harrisDiagonalRoot n a b = harrisDiagonalRoot n p q) : p = a ∧ q = b := by
  have h1 := LinearMap.congr_fun h (harrisDiagonalElement n (Pi.single a 1))
  have h2 := LinearMap.congr_fun h (harrisDiagonalElement n (Pi.single b 1))
  rw [harrisDiagonalRoot_single, harrisDiagonalRoot_single] at h1 h2
  have hI := Complex.I_ne_zero
  have hI' : -Complex.I ≠ Complex.I := by
    intro h'
    have := congrArg Complex.im h'
    norm_num at this
  have hI'' : Complex.I ≠ -Complex.I := fun h' => hI' h'.symm
  by_cases hpa : p = a <;> by_cases hqa : q = a <;> by_cases hpb : p = b <;>
    by_cases hqb : q = b <;> simp_all

/-- The matrix entries of `φ ⁅1 ⊗ X, Y⁆` for `X ∈ 𝔱`, where `φ = harrisZeroLieHom n`. -/
theorem harrisZeroLieHom_lie_diagonal_entry (X : 𝔱) (Y : (R₀).complexLieAlgebra) (p q : Fin n) :
    (harrisZeroLieHom n ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : (R₀).lieAlgebra), Y⁆).matrices () p q =
      (harrisDiagonalMatrix n X p p - harrisDiagonalMatrix n X q q) *
        (harrisZeroLieHom n Y).matrices () p q := by
  rw [LieHom.map_lie, harrisZeroLieHom_one_tmul, HarrisUnitaryLieAlgebra.matrices_lie]
  change (harrisDiagonalMatrix n X * (harrisZeroLieHom n Y).matrices () -
    (harrisZeroLieHom n Y).matrices () * harrisDiagonalMatrix n X) p q = _
  have hX : harrisDiagonalMatrix n X =
      Matrix.diagonal fun a => harrisDiagonalMatrix n X a a :=
    (isDiag_harrisDiagonalMatrix n X).diagonal_diag.symm
  rw [hX, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq]
  ring

/-- **Root spaces of `𝔱` in matrix entries**: `Y` lies in the root space of `α` if and only if
`(X_pp - X_qq) M_pq = α(X) M_pq` for every `X ∈ 𝔱` and every entry of the matrix `M` of `Y`. -/
theorem mem_rootSpace_harrisDiagonalCartan_iff {α : 𝔱 →ₗ[ℝ] ℂ} {Y : (R₀).complexLieAlgebra} :
    Y ∈ (R₀).rootSpace 𝔱 α ↔ ∀ (X : 𝔱) (p q : Fin n),
      (harrisDiagonalMatrix n X p p - harrisDiagonalMatrix n X q q) *
        (harrisZeroLieHom n Y).matrices () p q = α X * (harrisZeroLieHom n Y).matrices () p q := by
  rw [RealReductiveGroup.mem_rootSpace]
  refine forall_congr' fun X => ?_
  rw [← (harrisZeroLieHom_bijective n).1.eq_iff, map_smul]
  constructor
  · intro h p q
    rw [← harrisZeroLieHom_lie_diagonal_entry, h]
    rfl
  · intro h
    apply HarrisUnitaryLieAlgebra.ext
    funext u p q
    cases u
    rw [harrisZeroLieHom_lie_diagonal_entry, h p q]
    rfl

/-- A nonzero entry `M_pq` of an element of the root space of `α` forces `α = e_p - e_q`. -/
theorem eq_harrisDiagonalRoot_of_mem_rootSpace {α : 𝔱 →ₗ[ℝ] ℂ} {Y : (R₀).complexLieAlgebra}
    (hY : Y ∈ (R₀).rootSpace 𝔱 α) {p q : Fin n}
    (hpq : (harrisZeroLieHom n Y).matrices () p q ≠ 0) : α = harrisDiagonalRoot n p q := by
  ext X
  rw [harrisDiagonalRoot_apply]
  exact (mul_right_cancel₀ hpq ((mem_rootSpace_harrisDiagonalCartan_iff n).mp hY X p q)).symm

theorem harrisZeroLieHom_symm_harrisRootVector (a b : Fin n) :
    harrisZeroLieHom n ((harrisZeroLieEquiv n).symm (harrisRootVector () a b)) =
      harrisRootVector () a b := by
  rw [← harrisZeroLieEquiv_apply, LieEquiv.apply_symm_apply]

/-- **The root space of `e_a - e_b`** is the line through `E_ab`. -/
theorem mem_rootSpace_harrisDiagonalRoot_iff {a b : Fin n} (hab : a ≠ b)
    {Y : (R₀).complexLieAlgebra} :
    Y ∈ (R₀).rootSpace 𝔱 (harrisDiagonalRoot n a b) ↔
      ∃ z : ℂ, harrisZeroLieHom n Y = z • harrisRootVector () a b := by
  constructor
  · intro hY
    refine ⟨(harrisZeroLieHom n Y).matrices () a b, ?_⟩
    apply HarrisUnitaryLieAlgebra.ext
    funext u p q
    cases u
    rw [HarrisUnitaryLieAlgebra.matrices_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      harrisRootVector_entry]
    by_cases h : p = a ∧ q = b
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right (by simpa using h), mul_zero]
      by_contra hpq
      exact h (harrisDiagonalRoot_inj n hab (eq_harrisDiagonalRoot_of_mem_rootSpace n hY hpq))
  · rintro ⟨z, hz⟩
    rw [mem_rootSpace_harrisDiagonalCartan_iff, hz]
    intro X p q
    rw [HarrisUnitaryLieAlgebra.matrices_smul, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
      harrisRootVector_entry, harrisDiagonalRoot_apply]
    by_cases h : p = a ∧ q = b
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · rw [ite_eq_right (by simpa using h)]
      ring

/-- **The roots of `𝔱`** are the forms `e_a - e_b` with `a ≠ b`. -/
theorem isRoot_harrisDiagonalCartan_iff (α : 𝔱 →ₗ[ℝ] ℂ) :
    (R₀).IsRoot 𝔱 α ↔ ∃ a b, a ≠ b ∧ α = harrisDiagonalRoot n a b := by
  constructor
  · rintro ⟨hα, hY⟩
    obtain ⟨Y, hYmem, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
    obtain ⟨p, q, hpq⟩ : ∃ p q, (harrisZeroLieHom n Y).matrices () p q ≠ 0 := by
      by_contra h
      push Not at h
      apply hY0
      apply (harrisZeroLieHom_bijective n).1
      rw [map_zero]
      apply HarrisUnitaryLieAlgebra.ext
      funext u p q
      cases u
      exact h p q
    have hα' := eq_harrisDiagonalRoot_of_mem_rootSpace n hYmem hpq
    refine ⟨p, q, fun h => hα ?_, hα'⟩
    rw [hα', h, harrisDiagonalRoot_self]
  · rintro ⟨a, b, hab, rfl⟩
    refine ⟨harrisDiagonalRoot_ne_zero n hab, ?_⟩
    rw [Submodule.ne_bot_iff]
    refine ⟨(harrisZeroLieEquiv n).symm (harrisRootVector () a b),
      (mem_rootSpace_harrisDiagonalRoot_iff n hab).mpr
        ⟨1, by rw [harrisZeroLieHom_symm_harrisRootVector, one_smul]⟩, fun h => ?_⟩
    have := congrArg (fun Z => (harrisZeroLieHom n Z).matrices () a b) h
    simp only [harrisZeroLieHom_symm_harrisRootVector, harrisRootVector_entry, map_zero] at this
    simp only [and_self, ite_true] at this
    exact one_ne_zero this

/-- **Compact roots**: `e_a - e_b` is compact exactly when `E_ab` lies in the compact Lie
algebra. -/
theorem isCompactRoot_harrisDiagonalRoot_iff {a b : Fin n} (hab : a ≠ b) :
    (R₀).IsCompactRoot 𝔱 (harrisDiagonalRoot n a b) ↔ harrisRootVector () a b ∈ 𝔨 := by
  constructor
  · rintro ⟨-, hle⟩
    have hmem := hle ((mem_rootSpace_harrisDiagonalRoot_iff n hab).mpr
      ⟨1, by rw [harrisZeroLieHom_symm_harrisRootVector, one_smul]⟩)
    rw [← harrisZeroLieHom_symm_harrisRootVector]
    exact (harrisZeroLieHom_mem_compactLie_iff n _).mpr hmem
  · intro hE
    refine ⟨(isRoot_harrisDiagonalCartan_iff n _).mpr ⟨a, b, hab, rfl⟩, fun Y hY => ?_⟩
    obtain ⟨z, hz⟩ := (mem_rootSpace_harrisDiagonalRoot_iff n hab).mp hY
    have hk : harrisZeroLieHom n Y ∈ 𝔨 := hz ▸ (𝔨).smul_mem z hE
    exact (harrisZeroLieHom_mem_compactLie_iff n Y).mp hk

/-- `E_ab` lies in the compact Lie algebra exactly when `J_aa = J_bb`. -/
theorem harrisRootVector_mem_compactLie_iff (a b : Fin n) :
    harrisRootVector () a b ∈ 𝔨 ↔ J a a = J b b := by
  rw [Langlands.RealReductive.Bridge.mem_harrisUnitaryCompactLie_iff_entries]
  constructor
  · intro h
    by_contra hab
    have := h a b hab
    simp [harrisRootVector_entry] at this
  · intro h p q hpq
    rw [harrisRootVector_entry, ite_eq_right]
    rintro ⟨-, rfl, rfl⟩
    exact hpq h

end Langlands.RealReductive
