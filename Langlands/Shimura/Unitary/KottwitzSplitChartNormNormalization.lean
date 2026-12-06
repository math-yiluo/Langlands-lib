import Langlands.Shimura.Unitary.KottwitzSplitChartNormCoordinates

/-! # Exact representatives of norms in a split chart -/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}

attribute [local instance] padicFieldCharZero splitGeometricBaseAlgebra extensionAlgebraInst
  extensionScalarTowerInst factorAlgebra

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
variable {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}

include hsplit in
/-- A multiplier-one extension point conjugates the ordered norm to the scalar
extension of any representative of its stable base class. -/
theorem exists_conj_norm_eq_extendPoints_of_isNormOf
    (hx : IsStablyConjugate gamma x) (hδ : D.IsNormOf gamma δ) :
    ∃ h : D.ExtensionPoints, h⁻¹ * D.norm δ * h = D.extendPoints x ∧ h.1.2 = 1 := by
  classical
  choose a ha using upperFactor_isNormAssociated_of_isNormOf D hsplit hx hδ
  let e := extensionCoordinatesMulEquiv D hsplit
  let h := e.symm (a, 1)
  have he : e h = (a, 1) := e.apply_symm_apply _
  have hh : h.1.2 = 1 := by
    have hm := congrArg Prod.snd he
    rw [show (e h).2 = D.multiplierFactor h from extensionCoordinatesMulEquiv_snd D hsplit h]
      at hm
    have hv := congrArg (fun z : GeneralLinear 1 D.extension.field.Carrier => z.val 0 0) hm
    exact Units.ext hv
  refine ⟨h, ext_of_upperFactor D hsplit ?_ ?_, hh⟩
  · intro q
    have hq : upperFactor D hsplit q h = a q := by
      rw [← extensionCoordinatesMulEquiv_fst, show extensionCoordinatesMulEquiv D hsplit h = _ from he]
    rw [map_mul, map_mul, map_inv, hq,
      D.map_norm_of_twist _ (upperFactor D hsplit q) (upperFactor_twist D hsplit q) δ, ha q]
    rw [← extensionCoordinatesMulEquiv_fst, ← extensionCoordinates_apply]
    exact (extensionCoordinates_extendPoints_fst D hsplit x q).symm
  · change h.1.2⁻¹ * (D.norm δ).1.2 * h.1.2 = (D.extendPoints x).1.2
    rw [hh, inv_one, one_mul, mul_one]
    apply Units.ext
    have hmult := multiplier_norm_eq_of_isNormOf D hδ
    rw [← multiplier_eq_of_isStablyConjugate hx] at hmult
    exact D.extension.embedding.injective
      (hmult.trans (D.extension.embedding.commutes (baseFieldEquiv p (x.1.2 : BaseField p))).symm)

/-- A choice of multiplier-one conjugator between the ordered norm and the scalar extension
of a representative of its stable base class. -/
def splitChartNormConjugator (hx : IsStablyConjugate gamma x) (hδ : D.IsNormOf gamma δ) :
    D.ExtensionPoints :=
  (exists_conj_norm_eq_extendPoints_of_isNormOf D hsplit hx hδ).choose

/-- The chosen norm conjugator has multiplier one. -/
theorem splitChartNormConjugator_multiplier
    (hx : IsStablyConjugate gamma x) (hδ : D.IsNormOf gamma δ) :
    (splitChartNormConjugator D hsplit hx hδ).1.2 = 1 :=
  (exists_conj_norm_eq_extendPoints_of_isNormOf D hsplit hx hδ).choose_spec.2

/-- The norm conjugator makes the norm equal to the chosen base representative after scalar
extension. Acting by twisted conjugation with the same conjugator has the same effect on
the norm, and the resulting twisted representative commutes with the exact norm. -/
theorem splitChartNormConjugator_spec
    (hx : IsStablyConjugate gamma x) (hδ : D.IsNormOf gamma δ) :
    let h := splitChartNormConjugator D hsplit hx hδ
    h⁻¹ * D.norm δ * h = D.extendPoints x ∧
      D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x ∧
      Commute (h⁻¹ * δ * D.twist h) (D.extendPoints x) := by
  dsimp only
  let h := splitChartNormConjugator D hsplit hx hδ
  have hh : h⁻¹ * D.norm δ * h = D.extendPoints x :=
    (exists_conj_norm_eq_extendPoints_of_isNormOf D hsplit hx hδ).choose_spec.1
  have hN : D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x := by
    rw [norm_eq_iteratedNorm, iteratedNorm_twistedConj, twist_iterate_eq_self, ← hh]
    rfl
  refine ⟨hh, hN, ?_⟩
  have hc := inv_mul_iteratedNorm_mul D.twist (localDegree p θ nfun * j)
    (h⁻¹ * δ * D.twist h) (twist_iterate_eq_self D _)
  rw [← norm_eq_iteratedNorm, hN, twist_extendPoints] at hc
  exact (inv_mul_eq_iff_eq_mul.mp (by simpa only [mul_assoc] using hc)).symm

end Langlands.Shimura.KottwitzLocal
