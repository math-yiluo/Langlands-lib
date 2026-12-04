import Langlands.BaseChange.AuxiliaryTransferAlgebra
import Langlands.BaseChange.AuxiliaryRegularElliptic
import Langlands.BaseChange.AuxiliaryMatchingAssembly
import Langlands.BaseChange.AuxiliaryGaloisMatrix
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.GeneralLinearConjugationInduction
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-!
# Invariance properties of the induction transfer factor

The transfer factor `Δ^H_G = inductionTransferFactor b κ σ e₀` of Henniart–Herb §3.3
(printed p. 140) is invariant under conjugation in `GL_m(E)` and under the Galois action, and
transforms by `κ(c)^{m²·d(d-1)/2}` under the scalars `c ∈ Fˣ`. It does not depend on the
`F`-basis `b` of `E`.
-/

noncomputable section

namespace Langlands.BaseChange.AuxiliaryTransfer

open _root_.Polynomial Matrix Langlands.JacquetLanglands

universe u v

section Scaling

variable {R : Type*} [CommRing R]

theorem coeff_comp_C_mul_X (p : R[X]) (a : R) (i : ℕ) :
    (p.comp (C a * X)).coeff i = a ^ i * p.coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow,
      ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · rw [mul_zero]

end Scaling

section Field

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem charpoly_smul_eq_scaleRoots {z : K} (hz : z ≠ 0) (A : Matrix n n K) :
    (z • A).charpoly = A.charpoly.scaleRoots z := by
  ext i
  rw [ResidueRigidity.charpoly_smul hz, coeff_C_mul, coeff_comp_C_mul_X, coeff_scaleRoots,
    charpoly_natDegree_eq_dim]
  by_cases hi : i ≤ Fintype.card n
  · rw [inv_pow, pow_sub₀ _ hz hi]
    ring
  · push Not at hi
    have : A.charpoly.coeff i = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [charpoly_natDegree_eq_dim]
      exact hi
    rw [this, mul_zero, mul_zero, zero_mul]

end Field

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

theorem scalar_mul_val (z : Eˣ) (x : GeneralLinear m E) :
    ((GeneralLinear.scalar z * x : GeneralLinear m E) : Matrix (Fin m) (Fin m) E) =
      (z : E) • (x : Matrix (Fin m) (Fin m) E) := by
  change Matrix.scalar (Fin m) (z : E) * _ = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]

/-- The resultant of characteristic polynomials is homogeneous of degree `m²`. -/
theorem charpolyResultant_scalar_mul (z : Eˣ) (x y : GeneralLinear m E) :
    charpolyResultant (GeneralLinear.scalar z * x) (GeneralLinear.scalar z * y) =
      (z : E) ^ (m * m) * charpolyResultant x y := by
  unfold charpolyResultant
  rw [scalar_mul_val, scalar_mul_val, charpoly_smul_eq_scaleRoots (Units.ne_zero z),
    charpoly_smul_eq_scaleRoots (Units.ne_zero z), resultant_scaleRoots,
    charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- The number of ordered pairs `i < j` in `Fin d`. -/
def pairCount (d : ℕ) : ℕ := ∑ i : Fin d, (Finset.Ioi i).card

theorem orderedPairProduct_mul_const {M : Type*} [CommMonoid M] (c : M)
    (R : Fin d → Fin d → M) :
    orderedPairProduct (fun i j => c * R i j) = c ^ pairCount d * orderedPairProduct R := by
  unfold orderedPairProduct pairCount
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]

theorem cyclicResultantProduct_fieldScalar_mul (c : Fˣ) (γ : GeneralLinear m E) :
    cyclicResultantProduct σ d (fieldScalar m c * γ) =
      (algebraMap F E (c : F)) ^ (m * m * pairCount d) * cyclicResultantProduct σ d γ := by
  rw [cyclicResultantProduct_eq, cyclicResultantProduct_eq, pow_mul,
    ← orderedPairProduct_mul_const]
  congr 1
  funext i j
  rw [map_mul, map_mul, entrywiseAut_fieldScalar, entrywiseAut_fieldScalar]
  exact charpolyResultant_scalar_mul _ _ _

/-- `Δ̃` is invariant under conjugation. -/
theorem cyclicResultantProduct_conj (y γ : GeneralLinear m E) :
    cyclicResultantProduct σ d (y⁻¹ * γ * y) = cyclicResultantProduct σ d γ := by
  rw [cyclicResultantProduct_eq, cyclicResultantProduct_eq]
  congr 1
  funext i j
  unfold charpolyResultant
  have hc : ∀ τ : E ≃ₐ[F] E, ((entrywiseAut τ m (y⁻¹ * γ * y) : GeneralLinear m E) :
      Matrix (Fin m) (Fin m) E).charpoly =
      ((entrywiseAut τ m γ : GeneralLinear m E) : Matrix (Fin m) (Fin m) E).charpoly := by
    intro τ
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm,
      ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [hc, hc]

/-- In a cyclic extension every automorphism commutes with the generator's powers. -/
theorem exists_pow_eq (hσ : IsCyclicAlgebra σ d) (τ : E ≃ₐ[F] E) : ∃ k : ℕ, τ = σ ^ k := by
  obtain ⟨i, hi⟩ := (cyclicEmbeddings hσ).surjective τ
  exact ⟨i, hi.symm⟩

/-- `Δ̃(τ γ) = τ Δ̃(γ)`. -/
theorem cyclicResultantProduct_entrywiseAut (hσ : IsCyclicAlgebra σ d) (τ : E ≃ₐ[F] E)
    (γ : GeneralLinear m E) :
    cyclicResultantProduct σ d (entrywiseAut τ m γ) = τ (cyclicResultantProduct σ d γ) := by
  obtain ⟨k, rfl⟩ := exists_pow_eq hσ τ
  rw [cyclicResultantProduct_eq, cyclicResultantProduct_eq, orderedPairProduct, orderedPairProduct,
    map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← charpolyResultant_entrywiseAut, ← entrywiseAut_mul_apply, ← entrywiseAut_mul_apply,
    ← entrywiseAut_mul_apply, ← entrywiseAut_mul_apply, ← pow_add, ← pow_add, ← pow_add,
    ← pow_add, add_comm k, add_comm k]

section Two

variable (κ : Fˣ →* Circle) (e₀ : E)

theorem inductionTransferFactorTwo_eq_of_algebraMap {γ : GeneralLinear m E} {a : Fˣ}
    (h : algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ) :
    inductionTransferFactorTwo κ σ d e₀ γ = ((κ a : Circle) : ℂ) := by
  have hex : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ := ⟨a, h⟩
  unfold inductionTransferFactorTwo
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have : hex.choose = a := Units.ext ((algebraMap F E).injective (hex.choose_spec.trans h.symm))
  rw [this]

theorem inductionTransferFactorTwo_eq_zero {γ : GeneralLinear m E}
    (h : ¬ ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ) :
    inductionTransferFactorTwo κ σ d e₀ γ = 0 := by
  unfold inductionTransferFactorTwo
  rw [dite_eq_right_of_eq_false (eq_false h)]

/-- `Δ^{H,2}` is invariant under conjugation. -/
theorem inductionTransferFactorTwo_conj (y γ : GeneralLinear m E) :
    inductionTransferFactorTwo κ σ d e₀ (y⁻¹ * γ * y) = inductionTransferFactorTwo κ σ d e₀ γ := by
  by_cases h : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ
  · obtain ⟨a, ha⟩ := h
    rw [inductionTransferFactorTwo_eq_of_algebraMap κ e₀ ha,
      inductionTransferFactorTwo_eq_of_algebraMap κ e₀ (γ := y⁻¹ * γ * y) (a := a)
        (by rw [cyclicResultantProduct_conj]; exact ha)]
  · rw [inductionTransferFactorTwo_eq_zero κ e₀ h,
      inductionTransferFactorTwo_eq_zero κ e₀ (γ := y⁻¹ * γ * y)
        (by rwa [cyclicResultantProduct_conj])]

/-- `Δ^{H,2}` transforms by `κ(c)^{m² · #pairs}` under the scalars `c ∈ Fˣ`. -/
theorem inductionTransferFactorTwo_fieldScalar_mul (c : Fˣ) (γ : GeneralLinear m E) :
    inductionTransferFactorTwo κ σ d e₀ (fieldScalar m c * γ) =
      ((κ c : Circle) : ℂ) ^ (m * m * pairCount d) * inductionTransferFactorTwo κ σ d e₀ γ := by
  have hD := cyclicResultantProduct_fieldScalar_mul (σ := σ) (d := d) c γ
  by_cases h : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ
  · obtain ⟨a, ha⟩ := h
    rw [inductionTransferFactorTwo_eq_of_algebraMap κ e₀ ha,
      inductionTransferFactorTwo_eq_of_algebraMap κ e₀ (a := c ^ (m * m * pairCount d) * a)]
    · rw [map_mul, map_pow, Circle.coe_mul, Circle.coe_pow]
    · rw [Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow, ha, hD]
      ring
  · rw [inductionTransferFactorTwo_eq_zero κ e₀ h, mul_zero]
    apply inductionTransferFactorTwo_eq_zero κ e₀
    rintro ⟨a, ha⟩
    apply h
    refine ⟨(c ^ (m * m * pairCount d))⁻¹ * a, ?_⟩
    rw [hD] at ha
    rw [Units.val_mul, map_mul, ha, Units.val_inv_eq_inv_val, map_inv₀, Units.val_pow_eq_pow_val,
      map_pow]
    have hc : algebraMap F E (c : F) ≠ 0 := (_root_.map_ne_zero _).2 (Units.ne_zero c)
    field_simp

/-- `Δ^{H,2}` is Galois invariant when `σ e₀ = (-1)^{m(d-1)} e₀` and `κ(-1) = 1`. -/
theorem inductionTransferFactorTwo_entrywiseAut (hσ : IsCyclicAlgebra σ d)
    (he : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) (hκ : κ (-1) = 1) (τ : E ≃ₐ[F] E)
    (γ : GeneralLinear m E) :
    inductionTransferFactorTwo κ σ d e₀ (entrywiseAut τ m γ) =
      inductionTransferFactorTwo κ σ d e₀ γ := by
  obtain ⟨k, rfl⟩ := exists_pow_eq hσ τ
  have hpow : ∀ k : ℕ, (σ ^ k) e₀ = ((-1 : E) ^ (m * (d - 1))) ^ k * e₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, map_pow, map_neg, map_one, he]
      ring
  set sF : Fˣ := (-1) ^ (m * (d - 1) * k) with hsFdef
  have hsF : algebraMap F E (sF : F) = ((-1 : E) ^ (m * (d - 1))) ^ k := by
    rw [hsFdef, Units.val_pow_eq_pow_val, map_pow, Units.val_neg, Units.val_one, map_neg,
      map_one, pow_mul]
  have hτe : (σ ^ k) e₀ = algebraMap F E (sF : F) * e₀ := by rw [hsF, hpow]
  have hs2 : (sF : F) * sF = 1 := by
    rw [hsFdef, Units.val_pow_eq_pow_val, ← pow_add, ← two_mul, pow_mul, Units.val_neg,
      Units.val_one, neg_one_sq, one_pow]
  have hkey : e₀ * cyclicResultantProduct σ d (entrywiseAut (σ ^ k) m γ) =
      algebraMap F E (sF : F) * (σ ^ k) (e₀ * cyclicResultantProduct σ d γ) := by
    rw [cyclicResultantProduct_entrywiseAut hσ, map_mul, hτe, ← mul_assoc, ← mul_assoc,
      ← map_mul, hs2, map_one, one_mul]
  have hκs : κ sF = 1 := by
    rw [hsFdef, map_pow, hκ, one_pow]
  by_cases h : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ
  · obtain ⟨a, ha⟩ := h
    rw [inductionTransferFactorTwo_eq_of_algebraMap κ e₀ ha,
      inductionTransferFactorTwo_eq_of_algebraMap κ e₀ (a := sF * a)]
    · rw [map_mul, hκs, one_mul]
    · rw [hkey, ← ha, AlgEquiv.commutes, Units.val_mul, map_mul]
  · rw [inductionTransferFactorTwo_eq_zero κ e₀ h]
    apply inductionTransferFactorTwo_eq_zero κ e₀
    rintro ⟨a, ha⟩
    apply h
    refine ⟨sF * a, ?_⟩
    rw [hkey] at ha
    have h1 : (σ ^ k) (e₀ * cyclicResultantProduct σ d γ) = algebraMap F E ((sF : F) * a) := by
      rw [map_mul (algebraMap F E) (sF : F) (a : F), ha, ← mul_assoc, ← map_mul, hs2, map_one,
        one_mul]
    have h2 := congrArg ((σ ^ k).symm) h1
    rw [AlgEquiv.symm_apply_apply, AlgEquiv.commutes] at h2
    rw [Units.val_mul, h2]

end Two

section BasisChange

/-- The change of basis matrix between the column bases attached to two `F`-bases of `E`. -/
def basisChange (b b' : Module.Basis (Fin d) F E) (m : ℕ) : GeneralLinear (m * d) F :=
  ⟨(restrictionColumnBasis (m := m) b).toMatrix (restrictionColumnBasis (m := m) b'),
    (restrictionColumnBasis (m := m) b').toMatrix (restrictionColumnBasis (m := m) b),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩

theorem toMatrixAlgEquiv_eq_toMatrix {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F V] (c : Module.Basis ι F V) (f : Module.End F V) :
    LinearMap.toMatrixAlgEquiv c f = LinearMap.toMatrix c c f := by
  ext i j
  rw [LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]

/-- Restrictions for two bases differ by conjugation by the change of basis matrix. -/
theorem restrictionEmbedding_eq_basisChange (b b' : Module.Basis (Fin d) F E)
    (γ : GeneralLinear m E) :
    restrictionEmbedding b m γ =
      basisChange b b' m * restrictionEmbedding b' m γ * (basisChange b b' m)⁻¹ := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, restrictionEmbedding_val, restrictionEmbedding_val,
    restrictionMatrixAlgHom_eq_toMatrix, restrictionMatrixAlgHom_eq_toMatrix,
    toMatrixAlgEquiv_eq_toMatrix, toMatrixAlgEquiv_eq_toMatrix]
  exact (_root_.basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix _ _ _ _ _).symm

end BasisChange

section One

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem weylDiscriminant_conj' {n : ℕ} {K : Type*} [Field K] (u γ : GeneralLinear n K) :
    weylDiscriminant (u⁻¹ * γ * u) = weylDiscriminant γ := by
  have := weylDiscriminant_conj u⁻¹ γ
  rwa [inv_inv] at this

theorem inductionTransferFactorOne_conj (b : Module.Basis (Fin d) F E) (y γ : GeneralLinear m E) :
    inductionTransferFactorOne b (y⁻¹ * γ * y) = inductionTransferFactorOne b γ := by
  unfold inductionTransferFactorOne
  rw [map_mul, map_mul, map_inv, weylDiscriminant_conj', weylDiscriminant_conj']

theorem inductionTransferFactorOne_entrywiseAut (b : Module.Basis (Fin d) F E)
    (τ : E ≃ₐ[F] E) (γ : GeneralLinear m E) :
    inductionTransferFactorOne b (entrywiseAut τ m γ) = inductionTransferFactorOne b γ := by
  unfold inductionTransferFactorOne
  rw [restrictionEmbedding_entrywiseAut_galoisMatrixHom, weylDiscriminant_conj]
  have h : weylDiscriminant (entrywiseAut τ m γ) = τ (weylDiscriminant γ) := by
    exact (map_weylDiscriminant (τ : E →+* E) γ).symm
  rw [h, Algebra.norm_eq_of_algEquiv]

theorem inductionTransferFactorOne_fieldScalar_mul (b : Module.Basis (Fin d) F E) (c : Fˣ)
    (γ : GeneralLinear m E) :
    inductionTransferFactorOne b (fieldScalar m c * γ) = inductionTransferFactorOne b γ := by
  unfold inductionTransferFactorOne
  rw [map_mul, restrictionEmbedding_fieldScalar, weylDiscriminant_scalar_mul, fieldScalar,
    MonoidHom.comp_apply, weylDiscriminant_scalar_mul]

theorem inductionTransferFactorOne_basis (b b' : Module.Basis (Fin d) F E)
    (γ : GeneralLinear m E) :
    inductionTransferFactorOne b γ = inductionTransferFactorOne b' γ := by
  unfold inductionTransferFactorOne
  rw [restrictionEmbedding_eq_basisChange b b', weylDiscriminant_conj]

variable (κ : Fˣ →* Circle) (e₀ : E)

/-- **Conjugation invariance** of the transfer factor. -/
theorem inductionTransferFactor_conj (b : Module.Basis (Fin d) F E) (y γ : GeneralLinear m E) :
    inductionTransferFactor b κ σ e₀ (y⁻¹ * γ * y) = inductionTransferFactor b κ σ e₀ γ := by
  unfold inductionTransferFactor
  rw [inductionTransferFactorOne_conj, inductionTransferFactorTwo_conj]

/-- **Galois invariance** of the transfer factor. -/
theorem inductionTransferFactor_entrywiseAut (b : Module.Basis (Fin d) F E)
    (hσ : IsCyclicAlgebra σ d) (he : σ e₀ = (-1) ^ (m * (d - 1)) * e₀) (hκ : κ (-1) = 1)
    (τ : E ≃ₐ[F] E) (γ : GeneralLinear m E) :
    inductionTransferFactor b κ σ e₀ (entrywiseAut τ m γ) = inductionTransferFactor b κ σ e₀ γ := by
  unfold inductionTransferFactor
  rw [inductionTransferFactorOne_entrywiseAut, inductionTransferFactorTwo_entrywiseAut κ e₀ hσ he hκ]

/-- **Scalars.** -/
theorem inductionTransferFactor_fieldScalar_mul (b : Module.Basis (Fin d) F E) (c : Fˣ)
    (γ : GeneralLinear m E) :
    inductionTransferFactor b κ σ e₀ (fieldScalar m c * γ) =
      ((κ c : Circle) : ℂ) ^ (m * m * pairCount d) * inductionTransferFactor b κ σ e₀ γ := by
  unfold inductionTransferFactor
  rw [inductionTransferFactorOne_fieldScalar_mul, inductionTransferFactorTwo_fieldScalar_mul]
  ring

/-- **Independence of the basis.** -/
theorem inductionTransferFactor_basis (b b' : Module.Basis (Fin d) F E) (γ : GeneralLinear m E) :
    inductionTransferFactor b κ σ e₀ γ = inductionTransferFactor b' κ σ e₀ γ := by
  unfold inductionTransferFactor
  rw [inductionTransferFactorOne_basis b b']

end One

end Langlands.BaseChange.AuxiliaryTransfer
