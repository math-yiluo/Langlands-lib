import Langlands.Shimura.Unitary.HarrisDivisionUnitaryQuotient
import Langlands.Shimura.Unitary.HarrisClozelNormOneInvolution
import Langlands.Global.DivisionAlgebraUnitsCompactQuotientProof
import Langlands.TraceFormula.CanonicalCompactTwistedTraceExpansion

/-! # The compact ordinary and twisted trace formulas for the Harris datum -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField Topology
open scoped CompactlySupported CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.PositiveRealTorus
open Langlands.TraceFormula Langlands.GroupScheme Langlands.QuotientIntegration

namespace Langlands.Shimura.HarrisClozel

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

section Division

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [FiniteDimensional F A]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Hd" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "θd" => divisionNormOneInvolution D
local notation "θhom" => MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv θd)

include D in
omit [NumberField E] [IsScalarTower E F A] [Algebra E (Adeles F)]
  [IsScalarTower E F (Adeles F)] [FiniteDimensional F A] in
private theorem division_nontrivial : Nontrivial A :=
  Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)

/-- On the intrinsic adelic product, Clozel's involution is inversion on the
positive split centre and its norm-one restriction on the other factor. -/
theorem divisionAdelicInvolution_intrinsicNormOneDecomposition
    (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (p : intrinsicSubgroup F (canonicalTorus F Gd) × Nd) :
    divisionAdelicInvolutionContinuous D (intrinsicNormOneDecomposition F Gd hG p) =
      intrinsicNormOneDecomposition F Gd hG (p.1⁻¹, θd p.2) := by
  let : Nontrivial A := division_nontrivial D
  let c := positiveCentreEquiv F Gd hG
  have he (x : intrinsicSubgroup F (canonicalTorus F Gd) × Nd) :
      intrinsicNormOneDecomposition F Gd hG x = (c x.1).val * x.2.val := by
    rw [intrinsicNormOneDecomposition_apply, positiveCentreEquiv_coe]
  simp only [he]
  change divisionAdelicInvolution D ((c p.1).val * p.2.val) =
    (c p.1⁻¹).val * (θd p.2).val
  rw [map_mul, divisionAdelicInvolution_of_mem_canonicalSubgroup D hdiv (c p.1).property,
    map_inv]
  rfl

/-- The full twisted centralizer lies in the norm-one group. Its positive central
coordinate must equal its inverse, since Clozel's involution inverts that factor. -/
theorem divisionTwistedCentralizer_le_normOne (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (δ : Hd) : twistedCentralizer (divisionAdelicInvolutionContinuous D) δ ≤ Nd := by
  let : Nontrivial A := division_nontrivial D
  let e := intrinsicNormOneDecomposition F Gd hG
  let c := positiveCentreEquiv F Gd hG
  have hθ (p : intrinsicSubgroup F (canonicalTorus F Gd) × Nd) :
      divisionAdelicInvolutionContinuous D (e p) = e (p.1⁻¹, θd p.2) :=
    divisionAdelicInvolution_intrinsicNormOneDecomposition D hdiv hG p
  intro x hx
  obtain ⟨⟨a, y⟩, rfl⟩ := e.surjective x
  change (e (a, y))⁻¹ * δ * divisionAdelicInvolutionContinuous D (e (a, y)) = δ at hx
  have h := congrArg (fun z : Hd => (e.symm z).1) hx
  simp only [map_mul, map_inv, hθ, ContinuousMulEquiv.symm_apply_apply,
    Prod.fst_mul, Prod.fst_inv] at h
  have hsq : a⁻¹ * a⁻¹ = 1 := by
    apply mul_right_cancel (b := (e.symm δ).1)
    calc
      (a⁻¹ * a⁻¹) * (e.symm δ).1 = a⁻¹ * (e.symm δ).1 * a⁻¹ := by ac_rfl
      _ = 1 * (e.symm δ).1 := by rw [h, one_mul]
  have hsq' : a * a = 1 := by
    simpa only [mul_inv_rev, inv_inv, inv_one] using congrArg Inv.inv hsq
  let log := c.trans (positiveCentreLogEquiv F Gd hG)
  have hlog : log a * log a = 1 := by rw [← map_mul, hsq', map_one]
  have hzero : (2 : ℝ) • Multiplicative.toAdd (log a) = 0 := by
    rw [two_smul]
    exact congrArg Multiplicative.toAdd hlog
  have ha : a = 1 := by
    apply log.injective
    rw [map_one]
    exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)
  change e (a, y) ∈ Nd
  rw [ha, intrinsicNormOneDecomposition_apply, map_one, one_mul]
  exact y.property

/-- The pullback by Clozel's inverse-involution on the actual canonical quotient of the
Harris division group, composed on the left with right convolution. -/
def divisionCanonicalTwistedIntegratedAction (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (f : Hd → ℂ) (hfI : Integrable f (Measure.haar : Measure Hd)) :
    Lp ℂ 2 (canonicalMeasure F Gd) →L[ℂ] Lp ℂ 2 (canonicalMeasure F Gd) := by
  let : Nontrivial A := division_nontrivial D
  let : (Measure.haar : Measure Nd).IsMulRightInvariant :=
    normOneHaarRightInvariant F Gd hG.smooth hG.connectedSpace
  exact canonicalTwistedIntegratedAction F Gd hG (divisionAdelicInvolutionContinuous D)
    (divisionAdelicInvolution_mem_normOneSubgroup_iff D)
    (divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff D hdiv)
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D)
    (measurePreserving_divisionNormOneQuotientInvolution_symm D) f hfI

/-- The canonical twisted trace of a smooth compact test on the division group expands
in the contributing rational twisted classes of the actual norm-one group. -/
theorem divisionCanonicalTwistedTraceExpansion (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (f : Hd → ℂ) (hf : IsAdelicTestFunction F Gd f)
    (hfI : Integrable f (Measure.haar : Measure Hd)) :
    let op := divisionCanonicalTwistedIntegratedAction D hdiv hG f hfI
    let fC : C_c(Hd, ℂ) := ⟨⟨f, hf.1.1⟩, hf.2.1⟩
    let fOne := canonicalNormOneTest F Gd hG fC
    IsTraceClass op ∧ ∃ r : ContributingTwistedClasses (rationalNormOneSubgroup F Gd) θhom fOne,
      SimpleTraceGeometricExpansion (rationalNormOneSubgroup F Gd) θhom
        (Measure.haar : Measure Nd) fOne (operatorTrace op) r.representative := by
  let : Nontrivial A := division_nontrivial D
  let : Algebra.IsCentral F A := D.central
  let : (Measure.haar : Measure Nd).IsMulRightInvariant :=
    normOneHaarRightInvariant F Gd hG.smooth hG.connectedSpace
  have hc := (divisionAlgebraUnitsCompactQuotient F A hdiv hG).1
  exact canonicalCompactTwistedTraceExpansion F Gd hG (divisionAdelicInvolutionContinuous D)
    (divisionAdelicInvolution_mem_normOneSubgroup_iff D)
    (divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff D hdiv)
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D)
    (measurePreserving_divisionNormOneQuotientInvolution_symm D) hc f hf hfI

end Division

section Unitary

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "H₀" => AdelicGroupPoints ℚ G₀
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

omit [IsScalarTower E F A] in
/-- The unitary canonical quotient is the quotient by principal rational points. -/
theorem rationalUnitaryCanonicalRationalSubgroup (hdiv : D.IsDivision) :
    canonicalRationalSubgroup ℚ G₀ = AdelicGroupPoints.rationalSubgroup ℚ G₀ := by
  change canonicalSubgroup ℚ G₀ ⊔ AdelicGroupPoints.rationalSubgroup ℚ G₀ = _
  rw [D.rationalUnitaryCanonicalSubgroup_eq_bot hdiv, bot_sup_eq]

omit [IsScalarTower E F A] in
/-- Every adelic point of the unitary division group lies in its norm-one subgroup. -/
theorem rationalUnitaryNormOneSubgroup_eq_top (hdiv : D.IsDivision) (hG₀ : IsConnectedReductive G₀) :
    N₀ = ⊤ := by
  apply top_unique
  intro g _
  obtain ⟨⟨z, n⟩, rfl⟩ := (intrinsicNormOneDecomposition ℚ G₀ hG₀).surjective g
  have hz : (positiveCentreEquiv ℚ G₀ hG₀ z).val = (1 : H₀) :=
    Subgroup.mem_bot.mp ((le_of_eq (D.rationalUnitaryCanonicalSubgroup_eq_bot hdiv))
      (positiveCentreEquiv ℚ G₀ hG₀ z).property)
  rw [intrinsicNormOneDecomposition_apply ℚ G₀ hG₀ (z, n),
    ← positiveCentreEquiv_coe ℚ G₀ hG₀ z, hz, one_mul]
  exact n.property

omit [IsScalarTower E F A] in
/-- The ordinary trace on the canonical quotient of the unitary group of the Harris
division datum expands in the contributing rational conjugacy classes. -/
theorem rationalUnitaryCanonicalTraceExpansion (hdiv : D.IsDivision) (hG₀ : IsConnectedReductive G₀)
    (f : H₀ → ℂ) (hf : IsAdelicTestFunction ℚ G₀ f)
    (hfI : Integrable f (Measure.haar : Measure H₀)) :
    let op := canonicalIntegratedAction ℚ G₀ hG₀ f hfI
    let fOne := canonicalNormOneAverage ℚ G₀ hG₀ f
    IsTraceClass op ∧ ∃ r : ContributingTwistedClasses Γ₀ (MonoidHom.id N₀) fOne,
      SimpleTraceGeometricExpansion Γ₀ (MonoidHom.id N₀) (Measure.haar : Measure N₀)
        fOne (operatorTrace op) r.representative := by
  let : CompactSpace (CanonicalQuotient ℚ G₀) :=
    D.compactSpace_rationalUnitaryCanonicalQuotient hdiv hG₀
  let : CompactSpace (NormOneRationalQuotient ℚ G₀) :=
    (canonicalNormOneQuotientHomeomorph ℚ G₀ hG₀).symm.compactSpace
  obtain ⟨ht, m, r, hr, hcontrib, hcover, hGeom⟩ := canonicalCompactTraceExpansion ℚ G₀ hG₀
    (inferInstance : CompactSpace (NormOneRationalQuotient ℚ G₀)) f hf hfI
  exact ⟨ht, ⟨m, r, hr, hcontrib, hcover⟩, hGeom⟩

end Unitary

end Langlands.Shimura.HarrisClozel
