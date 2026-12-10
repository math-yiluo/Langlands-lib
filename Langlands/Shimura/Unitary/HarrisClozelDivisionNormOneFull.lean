import Langlands.Shimura.Unitary.HarrisClozelSignOrbitalAverage

/-! # Full and norm-one twisted orbital integrals on the Harris division group

For a norm-one point `x` of the adelic Harris division group `G_d(𝔸_F)`, the twisted orbital
integral of a compactly supported continuous test `f` at `x` is `2^{-r}` times the twisted
orbital integral on the norm-one subgroup of the canonical norm-one average of `f`
(`twistedOrbitalIntegral_eq_divisionCanonicalNormOne`). Here `r` is the rank of the positive
split centre (`divisionPositiveCentreRank`), and the centralizer measures correspond under
`divisionNormOneCentralizerEquiv`. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 700000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution
open scoped CompactlySupported CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "A₀" => intrinsicSubgroup F (canonicalTorus F Gd)
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))

omit [NumberField F] [IsTotallyComplex F] in
/-- The canonical central torus of the Harris division group is split. -/
theorem divisionCanonicalTorus_isSplit : IsSplitTorus (canonicalTorus F Gd).toGrp :=
  (isSplitComponent_canonicalComponent F Gd).1.1.1

variable (F A) in
/-- The rank of the positive split centre of the adelic Harris division group: the number of
coordinates of a splitting of its canonical central torus. -/
def divisionPositiveCentreRank : ℕ :=
  Nat.card (divisionCanonicalTorus_isSplit (F := F) (A := A)).choose

omit [IsTotallyComplex F] in
private theorem divisionPositiveCentre_eq_one (a : A₀) (ha : a⁻¹ * a⁻¹ = 1) : a = 1 := by
  let hT := divisionCanonicalTorus_isSplit (F := F) (A := A)
  let : Fintype hT.choose := @Fintype.ofFinite _ hT.choose_spec.1
  let l := (positiveLogCoordinateEquiv F _ hT.choose (Classical.choice hT.choose_spec.2)).toMulEquiv
  have h2 : a * a = 1 := by
    simpa only [mul_inv_rev, inv_inv, inv_one] using congrArg Inv.inv ha
  have hlog : l a * l a = 1 := by rw [← _root_.map_mul, h2, _root_.map_one]
  have hzero : (2 : ℝ) • Multiplicative.toAdd (l a) = 0 := by
    rw [two_smul]
    exact congrArg Multiplicative.toAdd hlog
  apply l.injective
  rw [_root_.map_one]
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

omit [IsTotallyComplex F] in
private theorem divisionNormOne_eq_decomposition (hG : IsConnectedReductive Gd) (m : Nd) :
    m.val = intrinsicNormOneDecomposition F Gd hG (1, m) := by
  rw [intrinsicNormOneDecomposition_apply, _root_.map_one, one_mul]

/-- **Full and norm-one twisted orbital integrals.** Let `x` be a norm-one point of the adelic
Harris division group and `f` a compactly supported continuous test on `G_d(𝔸_F)`. Let `μC` and
`μJ` be right-invariant Haar measures on the twisted centralizers of `x` in `G_d(𝔸_F)` and in
the norm-one subgroup, corresponding under `divisionNormOneCentralizerEquiv`, and let `ν`, `νN`
be quotient measures compatible with the Haar measures. If the orbit function of `f` at `x` is
integrable, then the full twisted orbital integral of `f` at `x` is `2^{-r}` times the
norm-one twisted orbital integral of `canonicalNormOneTest f` at `x`, where
`r = divisionPositiveCentreRank F A`. -/
theorem twistedOrbitalIntegral_eq_divisionCanonicalNormOne
    (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd) (x : Nd) (f : C_c(AG, ℂ))
    (μC : Measure (twistedCentralizer θ x.val)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x.val)))
    (hν : IsCompatible (twistedCentralizer θ x.val) (Measure.haar : Measure AG) μC ν)
    (μJ : Measure (twistedCentralizer θN x)) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
    (hE : MeasurePreserving (divisionNormOneCentralizerEquiv D hdiv hG x) μJ μC)
    (νN : Measure (LeftQuotient (twistedCentralizer θN x)))
    (hνN : IsCompatible (twistedCentralizer θN x) (Measure.haar : Measure Nd) μJ νN)
    (hfx : Integrable (twistedOrbitFunction θ x.val f) ν) :
    twistedOrbitalIntegral θ x.val ν f =
      ((2 : ℝ) ^ divisionPositiveCentreRank F A)⁻¹ •
        twistedOrbitalIntegral θN x νN (canonicalNormOneTest F Gd hG f) := by
  have hT := divisionCanonicalTorus_isSplit (F := F) (A := A)
  let I := hT.choose
  let : Fintype I := @Fintype.ofFinite _ hT.choose_spec.1
  let es : (canonicalTorus F Gd).toGrp ≅ splitTorus _ I := Classical.choice hT.choose_spec.2
  let : IsTopologicalGroup A₀ := positiveIsTopologicalGroup F _ I es
  let : LocallyCompactSpace A₀ := positiveLocallyCompactSpace F _ I es
  let : SecondCountableTopology A₀ := positiveSecondCountableTopology F _ I es
  let := canonical_finiteIndex F Gd hG
  let μZ := intrinsicCentreHaarMeasure F Gd hG
  let : μZ.IsHaarMeasure := intrinsicPositiveHaarMeasure_isHaarMeasure F Gd _ _
    (canonical_characterRestrict_injective F Gd centralSplitTorusCharacter hG)
    (isSplitComponent_canonicalComponent F Gd).1.2 hT
  let : (Measure.haar : Measure AG).IsMulRightInvariant := adelicHaarUnimodularity.2 F Gd hG
  have hfun : (canonicalNormOneTest F Gd hG f : Nd → ℂ) =
      fun m => ∫ a, f (intrinsicNormOneDecomposition F Gd hG (a, m)) ∂μZ := rfl
  have hcard : Fintype.card I = divisionPositiveCentreRank F A :=
    (Nat.card_eq_fintype_card).symm
  rw [hfun, ← hcard]
  exact twistedOrbitalIntegral_centralProduct_log (intrinsicNormOneDecomposition F Gd hG) θ θN
    (fun a m => divisionAdelicInvolution_intrinsicNormOneDecomposition D hdiv hG (a, m))
    x x.val (divisionNormOne_eq_decomposition hG x) Measure.haar Measure.haar μZ μC μJ ν νN
    (positiveLogCoordinateEquiv F _ I es) divisionPositiveCentre_eq_one
    (continuous_divisionAdelicInvolution D) (divisionNormOneInvolution D).continuous
    (measurePreserving_intrinsicNormOneDecomposition F Gd hG) hE hν hνN f hfx

end Langlands.Shimura.HarrisClozel
