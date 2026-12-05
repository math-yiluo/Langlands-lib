import Langlands.BaseChange.CyclicInductionGaloisConjugator
import Langlands.BaseChange.CyclicInductionRegularFactor
import Langlands.BaseChange.LeviClassSystem
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Mathlib.RingTheory.Norm.Basic

/-! # Galois covariance of the cyclic induction transfer factor -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open _root_.Langlands.Polynomial Langlands.JacquetLanglands

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {m d : ℕ}

private theorem map_charpolyResultant (σ : E ≃ₐ[F] E) (x y : GeneralLinear m E) :
    σ (charpolyResultant x y) =
      charpolyResultant (entrywiseAut σ m x) (entrywiseAut σ m y) := by
  have hpoly (z : GeneralLinear m E) :
      (entrywiseAut σ m z).val.charpoly = z.val.charpoly.map σ.toRingHom :=
    Matrix.charpoly_map _ _
  have hdeg (z : GeneralLinear m E) : z.val.charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  unfold charpolyResultant
  rw [hdeg (entrywiseAut σ m x), hdeg (entrywiseAut σ m y), hdeg x, hdeg y, hpoly x, hpoly y]
  exact (Polynomial.resultant_map_map _ _ m m σ.toRingHom).symm

private theorem map_cyclicResultantProduct (σ : E ≃ₐ[F] E) (x : GeneralLinear m E) :
    σ (cyclicResultantProduct σ d x) = cyclicResultantProduct σ d (entrywiseAut σ m x) := by
  have h (i : Fin d) :
      entrywiseAut σ m (entrywiseAut (σ ^ (i : ℕ)) m x) =
        entrywiseAut (σ ^ (i : ℕ)) m (entrywiseAut σ m x) := by
    rw [← entrywiseAut_mul_apply, ← entrywiseAut_mul_apply,
      ((Commute.refl σ).pow_right (i : ℕ)).eq]
  unfold cyclicResultantProduct
  simp only [map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun j _ => by rw [map_charpolyResultant, h i, h j]

private theorem inductionTransferFactorTwo_of_unit (κ : Fˣ →* Circle) (σ : E ≃ₐ[F] E)
    (e₀ : E) (x : GeneralLinear m E) (a : Fˣ)
    (ha : algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d x) :
    inductionTransferFactorTwo κ σ d e₀ x = (κ a : ℂ) := by
  have h : ∃ t : Fˣ, algebraMap F E (t : F) = e₀ * cyclicResultantProduct σ d x := ⟨a, ha⟩
  have hEq : h.choose = a :=
    Units.ext ((algebraMap F E).injective (h.choose_spec.trans ha.symm))
  rw [inductionTransferFactorTwo, dite_eq_left h, hEq]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- In the common regular locus the full transfer factor transforms by the
determinant character of the Galois conjugator. -/
theorem inductionTransferFactor_entrywiseAut (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    {e₀ : E} (he₀ : e₀ ≠ 0) (he : σ e₀ = (-1 : E) ^ (m * (d - 1)) * e₀)
    {x : GeneralLinear m E} (hx : IsRegularSemisimple (restrictionEmbedding b m x)) :
    inductionTransferFactor b κ σ e₀ (entrywiseAut σ m x) =
      (κ (GeneralLinear.determinant (cyclicInductionGaloisConjugator b m σ)) : ℂ) *
        inductionTransferFactor b κ σ e₀ x := by
  have hDiscr : weylDiscriminant (entrywiseAut σ m x) = σ (weylDiscriminant x) :=
    (map_weylDiscriminant σ.toRingHom x).symm
  have hOne : inductionTransferFactorOne b (entrywiseAut σ m x) =
      inductionTransferFactorOne b x := by
    rw [inductionTransferFactorOne, inductionTransferFactorOne,
      restrictionEmbedding_entrywiseAut_eq_conj, weylDiscriminant_conj, hDiscr,
      Algebra.norm_eq_of_algEquiv σ]
  let a := regularInductionFactorUnit hσ b he₀ he ⟨x, hx⟩
  have ha : algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d x :=
    algebraMap_regularInductionFactorUnit hσ b he₀ he ⟨x, hx⟩
  let s : Fˣ := (-1 : Fˣ) ^ (m * (d - 1))
  have hs : algebraMap F E ((s * a : Fˣ) : F) =
      e₀ * cyclicResultantProduct σ d (entrywiseAut σ m x) := by
    simp only [s, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      map_mul, map_pow, map_neg, map_one, ha, ← map_cyclicResultantProduct,
      cyclicResultantProduct_sigma hσ]
    exact mul_left_comm _ _ _
  rw [inductionTransferFactor, inductionTransferFactor, hOne,
    inductionTransferFactorTwo_of_unit κ σ e₀ _ (s * a) hs,
    inductionTransferFactorTwo_of_unit κ σ e₀ x a ha,
    determinant_cyclicInductionGaloisConjugator b σ hσ]
  change (inductionTransferFactorOne b x : ℂ) * (κ (s * a) : ℂ) =
    (κ s : ℂ) * ((inductionTransferFactorOne b x : ℂ) * (κ a : ℂ))
  rw [map_mul, Circle.coe_mul]
  ring

/-- The same covariance for each power of the generator, with the factor written through the
determinant of the Galois conjugator. `inductionTransferFactor_entrywiseAut_pow` (module
`Langlands.BaseChange.CyclicInductionGaloisConjugacy`) gives it as a power of
`κ (inductionSign m d)` without the regularity hypothesis. -/
theorem inductionTransferFactor_entrywiseAut_pow_galoisConjugator (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    {e₀ : E} (he₀ : e₀ ≠ 0) (he : σ e₀ = (-1 : E) ^ (m * (d - 1)) * e₀)
    {x : GeneralLinear m E} (hx : IsRegularSemisimple (restrictionEmbedding b m x)) (i : ℕ) :
    inductionTransferFactor b κ σ e₀ (entrywiseAut (σ ^ i) m x) =
      (κ (GeneralLinear.determinant (cyclicInductionGaloisConjugator b m σ)) : ℂ) ^ i *
        inductionTransferFactor b κ σ e₀ x := by
  induction i with
  | zero => simp only [pow_zero, entrywiseAut_one_apply, one_mul]
  | succ i ih =>
    have hreg : IsRegularSemisimple (restrictionEmbedding b m (entrywiseAut (σ ^ i) m x)) := by
      rw [restrictionEmbedding_entrywiseAut_eq_conj]
      simpa only [inv_inv] using
        isRegularSemisimple_conj hx (cyclicInductionGaloisConjugator b m (σ ^ i))⁻¹
    conv_lhs => rw [pow_succ', entrywiseAut_mul_apply]
    rw [inductionTransferFactor_entrywiseAut b κ hσ he₀ he hreg, ih, pow_succ', mul_assoc]

/-- On the regular restriction locus the squared absolute value of the
transfer factor is the ratio of the two absolute discriminants. -/
theorem star_inductionTransferFactor_mul (b : Module.Basis (Fin d) F E)
    (κ : Fˣ →* Circle) {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    {e₀ : E} (he₀ : e₀ ≠ 0) (he : σ e₀ = (-1 : E) ^ (m * (d - 1)) * e₀)
    {x : GeneralLinear m E} (hx : IsRegularSemisimple (restrictionEmbedding b m x)) :
    star (inductionTransferFactor b κ σ e₀ x) * inductionTransferFactor b κ σ e₀ x =
      ((LocalField.residueNormalizedAbsoluteValue F
          (weylDiscriminant (restrictionEmbedding b m x)) /
        LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F (weylDiscriminant x))) : ℝ) := by
  let a := regularInductionFactorUnit hσ b he₀ he ⟨x, hx⟩
  let r := inductionTransferFactorOne b x
  let w : ℂ := κ a
  have ha : algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d x :=
    algebraMap_regularInductionFactorUnit hσ b he₀ he ⟨x, hx⟩
  have hw : star w * w = 1 := by
    change (star (κ a : ℂ)) * (κ a : ℂ) = 1
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel]; rfl
  have hr : r ^ 2 = LocalField.residueNormalizedAbsoluteValue F
      (weylDiscriminant (restrictionEmbedding b m x)) /
      LocalField.residueNormalizedAbsoluteValue F (Algebra.norm F (weylDiscriminant x)) := by
    rw [show r = inductionTransferFactorOne b x from rfl, inductionTransferFactorOne,
      div_pow, Real.sq_sqrt ((LocalField.residueNormalizedAbsoluteValue F).nonneg _),
      Real.sq_sqrt ((LocalField.residueNormalizedAbsoluteValue F).nonneg _)]
  rw [inductionTransferFactor, inductionTransferFactorTwo_of_unit κ σ e₀ x a ha]
  change star ((r : ℂ) * w) * ((r : ℂ) * w) = _
  calc
    _ = (r : ℂ) ^ 2 * (star w * w) := by
      rw [star_mul, show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r]
      ring
    _ = _ := by rw [hw, mul_one, ← Complex.ofReal_pow, hr]

end Langlands.BaseChange
