import Langlands.Shimura.Unitary.HarrisClozelSignOrbitalProduct
import Langlands.Shimura.Unitary.HarrisClozelCompactTraceFormulas
import Langlands.TraceFormula.TwistedOrbitalCentralProduct
import Langlands.Global.AdelicHaarUnimodularityProof

/-! # Sign invariance after averaging the positive centre -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 700000

open MeasureTheory
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

section MeasureTransport

variable {G : Type u} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {H H' : Subgroup G}

/-- Carry the centralizer Haar measure along equality of embedded subgroups. -/
def transportOrbitSubgroupMeasure (h : H' = H) (μ : Measure H) : Measure H' :=
  h.symm ▸ μ

private theorem transportOrbitSubgroupMeasure_haar (h : H' = H) (μ : Measure H)
    [μ.IsHaarMeasure] : (transportOrbitSubgroupMeasure h μ).IsHaarMeasure := by
  subst H'
  exact ‹μ.IsHaarMeasure›

omit [TopologicalSpace G] in
private theorem transportOrbitSubgroupMeasure_rightInvariant (h : H' = H) (μ : Measure H)
    [μ.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h μ).IsMulRightInvariant := by
  subst H'
  exact ‹μ.IsMulRightInvariant›

variable [IsTopologicalGroup G] [BorelSpace G] in
private theorem isCompatible_orbitTransport (h : H' = H) (μ : Measure G) (η : Measure H)
    [η.IsMulRightInvariant] [(transportOrbitSubgroupMeasure h η).IsMulRightInvariant]
    (ν : Measure (LeftQuotient H)) (hc : IsCompatible H μ η ν) :
    IsCompatible H' μ (transportOrbitSubgroupMeasure h η) (transportOrbitQuotientMeasure h ν) := by
  subst H'
  exact hc

variable {N : Type u} [Group N] [MeasurableSpace N] {J J' : Subgroup N}

omit [TopologicalSpace G] in
private theorem measurePreserving_subgroupTransport
    (hJ : J' = J) (hH : H' = H) (e : J ≃* H) (e' : J' ≃* H') (i : N → G)
    (he : ∀ s : J, (e s).val = i s.val) (he' : ∀ s : J', (e' s).val = i s.val)
    (μ : Measure J) (η : Measure H) (hp : MeasurePreserving e μ η) :
    MeasurePreserving e' (transportOrbitSubgroupMeasure hJ μ)
      (transportOrbitSubgroupMeasure hH η) := by
  subst J' H'
  have heq : e' = e := MulEquiv.ext fun s => Subtype.ext ((he' s).trans (he s).symm)
  subst e'
  exact hp

end MeasureTransport

section Centre

variable {Z N G : Type u} [CommGroup Z] [Group N] [Group G]
    [TopologicalSpace Z] [TopologicalSpace N] [TopologicalSpace G]
    [IsTopologicalGroup Z] [IsTopologicalGroup N] [IsTopologicalGroup G]
    [LocallyCompactSpace Z] [LocallyCompactSpace N] [LocallyCompactSpace G]
    [SecondCountableTopology Z] [SecondCountableTopology N] [SecondCountableTopology G]
    [T2Space N] [T2Space G]
    [MeasurableSpace Z] [MeasurableSpace N] [MeasurableSpace G]
    [BorelSpace Z] [BorelSpace N] [BorelSpace G]
    {I : Type u} [Fintype I] [MeasurableSpace (Multiplicative (I → ℝ))]
    [BorelSpace (Multiplicative (I → ℝ))]
    (d : Z × N ≃ₜ* G) (l : Z ≃ₜ* Multiplicative (I → ℝ))
    (θ : G →* G) (θN : N →* N)
    (hθ : ∀ a : Z, ∀ n : N, θ (d (a, n)) = d (a⁻¹, θN n))
    (hZ : ∀ a : Z, a⁻¹ * a⁻¹ = 1 → a = 1)

include l in
/-- Equality of full twisted orbital integrals implies equality after the logarithmic
centre average when the two pairs of embedded centralizers share compatible measures. -/
theorem twistedOrbitalIntegral_centralAverage_eq_of_sameCentralizers
    (hθc : Continuous θ) (hθNc : Continuous θN)
    (x y : N) (xG yG : G) (hx : xG = d (1, x)) (hy : yG = d (1, y))
    (hJ : twistedCentralizer θN y = twistedCentralizer θN x)
    (hC : twistedCentralizer θ yG = twistedCentralizer θ xG)
    (μZ : Measure Z) [μZ.IsHaarMeasure] [μZ.IsInvInvariant] [SigmaFinite μZ]
    (μN : Measure N) [μN.IsHaarMeasure] (μG : Measure G) [μG.IsHaarMeasure]
    (hd : MeasurePreserving d (μZ.prod μN) μG)
    (μJ : Measure (twistedCentralizer θN x)) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
    (μC : Measure (twistedCentralizer θ xG)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (hE : MeasurePreserving (twistedCentralizerCentralProductEquiv d θ θN hθ x xG hx hZ) μJ μC)
    (νN : Measure (LeftQuotient (twistedCentralizer θN x)))
    (νG : Measure (LeftQuotient (twistedCentralizer θ xG)))
    (hνN : IsCompatible (twistedCentralizer θN x) μN μJ νN)
    (hνG : IsCompatible (twistedCentralizer θ xG) μG μC νG)
    (f : C_c(G, ℂ)) (hf : Integrable (twistedOrbitFunction θ xG f) νG)
    (hf' : Integrable (twistedOrbitFunction θ yG f) (transportOrbitQuotientMeasure hC νG))
    (heq : twistedOrbitalIntegral θ xG νG f =
      twistedOrbitalIntegral θ yG (transportOrbitQuotientMeasure hC νG) f) :
    twistedOrbitalIntegral θN x νN (fun n => ∫ a, f (d (a, n)) ∂μZ) =
      twistedOrbitalIntegral θN y (transportOrbitQuotientMeasure hJ νN)
        (fun n => ∫ a, f (d (a, n)) ∂μZ) := by
  let E := twistedCentralizerCentralProductEquiv d θ θN hθ x xG hx hZ
  let E' := twistedCentralizerCentralProductEquiv d θ θN hθ y yG hy hZ
  let μJ' := transportOrbitSubgroupMeasure hJ μJ
  let μC' := transportOrbitSubgroupMeasure hC μC
  let νN' := transportOrbitQuotientMeasure hJ νN
  let νG' := transportOrbitQuotientMeasure hC νG
  let : μJ'.IsHaarMeasure := transportOrbitSubgroupMeasure_haar hJ μJ
  let : μJ'.IsMulRightInvariant := transportOrbitSubgroupMeasure_rightInvariant hJ μJ
  let : μC'.IsHaarMeasure := transportOrbitSubgroupMeasure_haar hC μC
  let : μC'.IsMulRightInvariant := transportOrbitSubgroupMeasure_rightInvariant hC μC
  have hE' : MeasurePreserving E' μJ' μC' :=
    measurePreserving_subgroupTransport hJ hC E E' (fun n => d (1, n))
      (twistedCentralizerCentralProductEquiv_val d θ θN hθ x xG hx hZ)
      (twistedCentralizerCentralProductEquiv_val d θ θN hθ y yG hy hZ) μJ μC hE
  have hl := twistedOrbitalIntegral_centralProduct_log d θ θN hθ x xG hx μG μN μZ μC μJ νG νN
    l hZ hθc hθNc hd hE hνG hνN f hf
  have hr := twistedOrbitalIntegral_centralProduct_log d θ θN hθ y yG hy μG μN μZ μC' μJ' νG' νN'
    l hZ hθc hθNc hd hE' (isCompatible_orbitTransport hC μG μC νG hνG)
    (isCompatible_orbitTransport hJ μN μJ νN hνN) f hf'
  have hn : ((2 : ℝ) ^ Fintype.card I)⁻¹ ≠ 0 := by positivity
  exact smul_right_injective ℂ hn (hl.symm.trans (heq.trans hr))

end Centre

/-- In a commutative group with real logarithmic coordinates, `a⁻¹ * a⁻¹ = 1` forces
`a = 1`. -/
private theorem eq_one_of_inv_mul_inv_eq_one {Z : Type*} [CommGroup Z] {I : Type*}
    (l : Z ≃* Multiplicative (I → ℝ)) (a : Z) (ha : a⁻¹ * a⁻¹ = 1) : a = 1 := by
  have h2 : a * a = 1 := by
    simpa only [mul_inv_rev, inv_inv, inv_one] using congrArg Inv.inv ha
  have hlog : l a * l a = 1 := by rw [← map_mul, h2, map_one]
  have hzero : (2 : ℝ) • Multiplicative.toAdd (l a) = 0 := by
    rw [two_smul]
    exact congrArg Multiplicative.toAdd hlog
  apply l.injective
  rw [map_one]
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

section Division

open NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj

attribute [local instance] complexGroup_borelSpace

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
private theorem canonicalDivisionSplit : IsSplitTorus (canonicalTorus F Gd).toGrp :=
  (isSplitComponent_canonicalComponent F Gd).1.1.1

private theorem divisionInvolution_decomposition (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (a : A₀) (m : Nd) :
    θ (intrinsicNormOneDecomposition F Gd hG (a, m)) =
      intrinsicNormOneDecomposition F Gd hG (a⁻¹, θN m) :=
  divisionAdelicInvolution_intrinsicNormOneDecomposition D hdiv hG (a, m)

omit [IsTotallyComplex F] in
private theorem positiveCentre_eq_one (a : A₀) (ha : a⁻¹ * a⁻¹ = 1) : a = 1 := by
  let hT := canonicalDivisionSplit (F := F) (A := A)
  let : Fintype hT.choose := @Fintype.ofFinite _ hT.choose_spec.1
  exact eq_one_of_inv_mul_inv_eq_one
    (positiveLogCoordinateEquiv F _ hT.choose (Classical.choice hT.choose_spec.2)).toMulEquiv a ha

omit [IsTotallyComplex F] in
private theorem normOne_eq_decomposition (hG : IsConnectedReductive Gd) (m : Nd) :
    m.val = intrinsicNormOneDecomposition F Gd hG (1, m) := by
  rw [intrinsicNormOneDecomposition_apply, _root_.map_one, one_mul]

/-- The norm-one twisted centralizer of `m` is the full twisted centralizer of `m` in the
division adelic group, since the involution inverts the positive centre. -/
def divisionNormOneCentralizerEquiv (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (m : Nd) : twistedCentralizer θN m ≃* twistedCentralizer θ m.val :=
  twistedCentralizerCentralProductEquiv (intrinsicNormOneDecomposition F Gd hG) θ θN
    (divisionInvolution_decomposition D hdiv hG) m m.val (normOne_eq_decomposition hG m)
    positiveCentre_eq_one

@[simp] theorem divisionNormOneCentralizerEquiv_val (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (m : Nd) (c : twistedCentralizer θN m) :
    (divisionNormOneCentralizerEquiv D hdiv hG m c : AG) = (c.val : AG) := by
  change intrinsicNormOneDecomposition F Gd hG (1, c.val) = _
  exact (normOne_eq_decomposition hG c.val).symm

section Sign

variable [Algebra.IsCentral F A] (δ : Aˣ)
  [hreg : Fact (Langlands.JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]

local notation "aθ" => (D.involution.baseChange (Adeles E))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ

private local instance : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

variable (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
  (x : normOneSubgroup F (divisionGroup (E := F) (A := A)))
  (v : NumberField.InfinitePlace F)
  (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
  (σ : AlgebraInvolution ℝ (MatrixAlgebra n))

local notation "loc" => (fun z : AG => e (atPlace F Gd (.inl v) z))
local notation "θ₁" => (matrixTwistHom σ)

/-- Clozel's sign translation preserves the twisted orbital integrals of the canonical
norm-one average of a factored test on the Harris division group, for norm-one
quotient measures carried along the equality of embedded centralizers. -/
theorem divisionRegularNormSignUnit_mul_canonicalNormOneOrbitalIntegral
    (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (he : ∀ a : PlaceGroupPoints F Gd (.inl v),
      e (divisionRealPlaceInvolution D v a) = σ.inverseUnits (e a))
    (hx : (aθ).twistedNorm (coord x.val) = (aθ).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w)
    (S : Finset (Place F)) (hi : (.inl v : Place F) ∈ S)
    (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (f : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U f)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    (hφ : HasEllipticTwistedOrbitalIntegrals σ μreal (fLocal (.inl v) ∘ e.symm))
    (hr : ClozelRealPlace.IsRegular (σ.twistedNorm (loc x.val)))
    (μC₁ : Measure (twistedCentralizer θ₁ (loc x.val)))
    [μC₁.IsHaarMeasure] [μC₁.IsMulRightInvariant]
    (ν₁ : Measure (LeftQuotient (twistedCentralizer θ₁ (loc x.val))))
    (hν₁ : IsCompatible (twistedCentralizer θ₁ (loc x.val)) μreal μC₁ ν₁)
    (c : ℝ) (hdensity : HasTraceDensity μC₁
      (fun a => (a.val : MatrixAlgebra n)) (twistedCentralizerLie σ (loc x.val)) c)
    (μC : Measure (twistedCentralizer θ x.val)) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x.val)))
    (hν : IsCompatible (twistedCentralizer θ x.val) (Measure.haar : Measure AG) μC ν)
    (μJ : Measure (twistedCentralizer θN x)) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant]
    (hE : MeasurePreserving (divisionNormOneCentralizerEquiv D hdiv hG x) μJ μC)
    (νN : Measure (LeftQuotient (twistedCentralizer θN x)))
    (hνN : IsCompatible (twistedCentralizer θN x) (Measure.haar : Measure Nd) μJ νN)
    (hfx : Integrable (twistedOrbitFunction θ x.val f) ν)
    (hfy : Integrable (twistedOrbitFunction θ (divisionRegularNormSignUnit D δ w * x).val f)
      (transportOrbitQuotientMeasure
        (divisionRegularNormSignUnit_mul_fullTwistedCentralizer D δ w x hx) ν)) :
    twistedOrbitalIntegral θN x νN (canonicalNormOneTest F Gd hG f) =
      twistedOrbitalIntegral θN (divisionRegularNormSignUnit D δ w * x)
        (transportOrbitQuotientMeasure
          (divisionRegularNormSignUnit_mul_twistedCentralizer D δ w x hx) νN)
        (canonicalNormOneTest F Gd hG f) := by
  have hT := canonicalDivisionSplit (F := F) (A := A)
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
  have heq := divisionRegularNormSignUnit_mul_twistedOrbitalIntegral D δ w x v e σ he hx hv
    S hi fLocal U f hf μreal hφ hr μC₁ ν₁ hν₁ c hdensity Measure.haar μC ν hν
  have hfun : (canonicalNormOneTest F Gd hG f : Nd → ℂ) =
      fun m => ∫ a, f (intrinsicNormOneDecomposition F Gd hG (a, m)) ∂μZ := rfl
  rw [hfun]
  exact twistedOrbitalIntegral_centralAverage_eq_of_sameCentralizers
    (intrinsicNormOneDecomposition F Gd hG) (positiveLogCoordinateEquiv F _ I es) θ θN
    (divisionInvolution_decomposition D hdiv hG) positiveCentre_eq_one
    (continuous_divisionAdelicInvolution D) (divisionNormOneInvolution D).continuous
    x (divisionRegularNormSignUnit D δ w * x) x.val (divisionRegularNormSignUnit D δ w * x).val
    (normOne_eq_decomposition hG x) (normOne_eq_decomposition hG _)
    (divisionRegularNormSignUnit_mul_twistedCentralizer D δ w x hx)
    (divisionRegularNormSignUnit_mul_fullTwistedCentralizer D δ w x hx)
    μZ Measure.haar Measure.haar (measurePreserving_intrinsicNormOneDecomposition F Gd hG)
    μJ μC hE νN ν hνN hν f hfx hfy heq

end Sign

end Division

end Langlands.Shimura.HarrisClozel
