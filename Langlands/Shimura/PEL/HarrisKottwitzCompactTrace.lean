import Langlands.Shimura.PEL.HarrisKottwitzAdelicTest
import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.TraceFormula.CanonicalCompactTraceExpansion
import Langlands.TraceFormula.CompactCentralizerMeasures
import Langlands.TraceFormula.DivisionAlgebraTraceMatching
import Langlands.Global.AdelicGroupPolish

/-! # The compact trace in Harris quotient coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj
open Langlands.Analysis.OperatorIdeals Langlands.BaseChange Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

private def leftQuotientHomeomorph {H H' : Type*} [Group H] [Group H']
    [TopologicalSpace H] [TopologicalSpace H']
    (e : H ≃ₜ* H') (R : Subgroup H) (R' : Subgroup H')
    (he : ∀ x : H, e x ∈ R' ↔ x ∈ R) : LeftQuotient R ≃ₜ LeftQuotient R' :=
  Homeomorph.Quotient.congr e.toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ R ↔ e y * (e x)⁻¹ ∈ R'
    rw [← _root_.map_inv, ← _root_.map_mul, he])

set_option maxHeartbeats 850000 in
private theorem ordinaryGeometricMeasures_transport {H H' : Type*} [Group H] [Group H']
    [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace H'] [IsTopologicalGroup H'] [MeasurableSpace H'] [BorelSpace H']
    (e : H ≃ₜ* H') {R : Subgroup H} {R' : Subgroup H'}
    (he : ∀ x : H, e x ∈ R' ↔ x ∈ R) {r : H} {r' : H'} (hr : e r = r')
    {mH : Measure H} (d : TwistedGeometricMeasures R (MonoidHom.id H) r mH) :
    ∃ d' : TwistedGeometricMeasures R' (MonoidHom.id H') r' (Measure.map e mH),
      d'.rational Set.univ = d.rational Set.univ ∧
      ∀ (f : H → ℂ) (f' : H' → ℂ),
        (∀ x : H, f' ((e x)⁻¹ * r' * e x) = f (x⁻¹ * r * x)) → d'.term f' = d.term f := by
  let C := twistedCentralizer (MonoidHom.id H) r
  let C' := twistedCentralizer (MonoidHom.id H') r'
  let J := R.subgroupOf C
  let J' := R'.subgroupOf C'
  have hc (x : H) : e x ∈ C' ↔ x ∈ C := by
    change (e x)⁻¹ * r' * e x = r' ↔ x⁻¹ * r * x = r
    rw [← hr, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, e.injective.eq_iff]
  let ec := subgroupContinuousMulEquiv e C C' hc
  let eqc := leftQuotientHomeomorph e C C' hc
  have hj (x : C) : ec x ∈ J' ↔ x ∈ J := he x.val
  let ej := subgroupContinuousMulEquiv ec J J' hj
  let eqj := leftQuotientHomeomorph ec J J' hj
  let := d.rightInvariant
  let := d.finiteOnCompacts
  let := d.openPos
  let μC : Measure C' := Measure.map ec d.centralizer
  let : μC.IsMulRightInvariant := isMulRightInvariant_map ec _
  have hf : IsFiniteMeasureOnCompacts μC :=
    Measure.IsFiniteMeasureOnCompacts.map d.centralizer ec.toHomeomorph
  have hp : μC.IsOpenPosMeasure := ec.continuous.isOpenPosMeasure_map ec.surjective
  have hC := isCompatible_map_equiv e C C' ec (fun _ => rfl) eqc (fun _ => rfl)
    mH d.centralizer d.orbital d.orbital_compatible
  have hJ : IsCompatible J' μC Measure.count (Measure.map eqj d.rational) := by
    have h := isCompatible_map_equiv ec J J' ej (fun _ => rfl) eqj (fun _ => rfl)
      d.centralizer Measure.count d.rational d.rational_compatible
    have hcount : Measure.map (⇑ej) (Measure.count : Measure J) = (Measure.count : Measure J') :=
      map_count_measurableEquiv ej.toHomeomorph.toMeasurableEquiv
    simpa only [hcount] using h
  let d' : TwistedGeometricMeasures R' (MonoidHom.id H') r' (Measure.map e mH) :=
    ⟨μC, inferInstance, hf, hp, Measure.map eqc d.orbital, Measure.map eqj d.rational, hC, hJ⟩
  have hvol : d'.rational Set.univ = d.rational Set.univ := by
    change Measure.map eqj d.rational Set.univ = d.rational Set.univ
    rw [Measure.map_apply eqj.continuous.measurable MeasurableSet.univ, Set.preimage_univ]
  refine ⟨d', hvol, ?_⟩
  intro f f' horbit
  rw [TwistedGeometricMeasures.term, TwistedGeometricMeasures.term, hvol]
  congr 1
  change (∫ q, twistedOrbitFunction (MonoidHom.id H') r' f' q
      ∂Measure.map eqc.toMeasurableEquiv d.orbital) =
    ∫ q, twistedOrbitFunction (MonoidHom.id H) r f q ∂d.orbital
  rw [integral_map_equiv eqc.toMeasurableEquiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x => exact horbit x

open AlgebraInvolution KottwitzReal KottwitzGlobal
open Langlands.HarmonicAnalysis (SchwartzBruhat)
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "H" => normOneSubgroup ℚ G
local notation "Γ" => rationalNormOneSubgroup ℚ G

/-- The Haar measure on the actual norm-one group in Harris quotient coordinates. -/
def normOneQuotientPointsHaar (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    Measure (QuotientPoints σ) :=
  let e : H ≃ₜ* QuotientPoints σ := D.normOneAdelicPointsContinuousEquiv hD hG
  Measure.map e (Measure.haar : Measure H)

set_option maxHeartbeats 2200000 in
/-- The canonical integrated trace of an adelic extension has the Harris geometric
expansion in the positive-scalar quotient, with unit rational centralizer covolumes. -/
theorem canonicalIntegratedAction_eq_geometricSide (hD : D.IsDivision)
    (hG : IsConnectedReductive G)
    {χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ}
    (f : TestFunction σ χ) (φ : SchwartzBruhat Gf)
    (ψ : AdelicGroupPoints ℚ G → ℂ) (hψ : IsAdelicTestFunction ℚ G ψ)
    (hψI : Integrable ψ (Measure.haar : Measure (AdelicGroupPoints ℚ G)))
    (havg : ∀ x : H,
      let y := D.normOneAdelicPointsContinuousEquiv hD hG x
      canonicalNormOneAverage ℚ G hG ψ x = f.toFun y.1.val * finiteWeightedTest σ χ φ y.2) :
    letI := D.finite_rat
    let op := canonicalIntegratedAction ℚ G hG ψ hψI
    IsTraceClass op ∧
      ∃ S : GeometricSide σ (D.normOneQuotientPointsHaar hD hG) f.toFun φ,
        (∀ j, S.rationalQuotientMeasure j Set.univ = 1) ∧ operatorTrace op = S.value := by
  let := D.finite_rat
  dsimp only
  let e : H ≃ₜ* QuotientPoints σ := D.normOneAdelicPointsContinuousEquiv hD hG
  let avg := canonicalNormOneAverage ℚ G hG ψ
  have hcpt := (D.compactNormOneRationalQuotients hD).2
  let : CompactSpace (LeftQuotient Γ) := hcpt
  let : DiscreteTopology Γ := rationalNormOneSubgroup_discreteTopology ℚ G
  let : (Measure.haar : Measure H).IsMulRightInvariant :=
    normOneHaarRightInvariant ℚ G hG.smooth hG.connectedSpace
  obtain ⟨ht, m, r, hdist, -, hcov, hexp⟩ :=
    canonicalCompactTraceExpansion ℚ G hG hcpt ψ hψ hψI
  let rn := rationalNormOneEquiv ℚ G
  let q (j : Fin m) := rn.symm (r j)
  let g (j : Fin m) := D.rationalPointsEquiv (q j)
  have hq (j : Fin m) : rationalNormOne ℚ G (q j) = (r j : H) :=
    congrArg Subtype.val (rn.apply_symm_apply (r j))
  have he (j : Fin m) : e (r j : H) = rationalPoint σ (g j) := by
    rw [← hq j]
    exact D.normOneAdelicPointsContinuousEquiv_rational hD hG (q j)
  have hcompare (g₀ : D.rationalInvolution.similitudes) (z : H) (y : H)
      (hy : e y = rationalPoint σ g₀) :
      orbitTest σ f.toFun φ g₀ ((e z)⁻¹ * rationalPoint σ g₀ * e z) =
        avg (z⁻¹ * y * z) := by
    rw [orbitTest_eq_mul_finiteWeightedTest]
    have h := havg (z⁻¹ * y * z)
    change avg (z⁻¹ * y * z) = f.toFun (e (z⁻¹ * y * z)).1.val *
      finiteWeightedTest σ χ φ (e (z⁻¹ * y * z)).2 at h
    simpa only [_root_.map_mul, _root_.map_inv, hy] using h.symm
  have hdistinct (j k : Fin m) (hjk : IsConj (g j) (g k)) : j = k := by
    obtain ⟨z, hz⟩ := isConj_iff.mp hjk
    let a := D.rationalPointsEquiv.symm z
    have haz : D.rationalPointsEquiv a = z := D.rationalPointsEquiv.apply_symm_apply z
    have ha : (a⁻¹)⁻¹ * q j * a⁻¹ = q k := by
      apply D.rationalPointsEquiv.injective
      simpa only [g, inv_inv, _root_.map_mul, _root_.map_inv, haz] using hz
    apply hdist j k
    rw [← hq j, ← hq k, rationalNormOne_conjugate_iff]
    exact ⟨a⁻¹, ha⟩
  have hcovers (g₀ : D.rationalInvolution.similitudes)
      (hg₀ : ∃ z : QuotientPoints σ, orbitTest σ f.toFun φ g₀
        (z⁻¹ * rationalPoint σ g₀ * z) ≠ 0) : ∃ j, IsConj (g j) g₀ := by
    obtain ⟨w, hw⟩ := hg₀
    obtain ⟨z, rfl⟩ := e.surjective w
    let a := D.rationalPointsEquiv.symm g₀
    let y := rn a
    have hy : e (y : H) = rationalPoint σ g₀ :=
      (D.normOneAdelicPointsContinuousEquiv_rational hD hG a).trans
        (congrArg (rationalPoint σ) (D.rationalPointsEquiv.apply_symm_apply g₀))
    rw [hcompare g₀ z y hy] at hw
    obtain ⟨j, hj⟩ := hcov y ⟨z, hw⟩
    rw [← hq j, coe_rationalNormOneEquiv, rationalNormOne_conjugate_iff] at hj
    obtain ⟨b, hb⟩ := hj
    have ha : D.rationalPointsEquiv a = g₀ := D.rationalPointsEquiv.apply_symm_apply g₀
    refine ⟨j, isConj_iff.mpr ⟨(D.rationalPointsEquiv b)⁻¹, ?_⟩⟩
    simpa only [g, _root_.map_mul, _root_.map_inv, inv_inv, ha] using
      congrArg D.rationalPointsEquiv hb
  choose d hd using fun j => exists_unitCovolume_geometricMeasures (Measure.haar : Measure H)
    Γ (r j : H) (compactSpace_rationalCentralizer_of_compact Γ (r j))
  have htrace := (bundledGeometricTraceSum Γ (MonoidHom.id H) Measure.haar avg
    (operatorTrace (canonicalIntegratedAction ℚ G hG ψ hψI)) r hexp d).2
  choose d' hdvol hterm using fun j => ordinaryGeometricMeasures_transport e
    (D.normOneAdelicPointsContinuousEquiv_mem_rationalSubgroup hD hG) (he j) (d j)
  let S : GeometricSide σ (D.normOneQuotientPointsHaar hD hG) f.toFun φ :=
    { count := m
      rep := g
      distinct := hdistinct
      covers := hcovers
      centralizerMeasure := fun j => (d' j).centralizer
      rightInvariant := fun j => (d' j).rightInvariant
      finiteOnCompacts := fun j => (d' j).finiteOnCompacts
      openPos := fun j => (d' j).openPos
      quotientMeasure := fun j => (d' j).orbital
      rationalQuotientMeasure := fun j => (d' j).rational
      compatible := fun j => (d' j).orbital_compatible
      rationalCompatible := fun j => (d' j).rational_compatible }
  refine ⟨ht, S, fun j => (hdvol j).trans (hd j), htrace.trans ?_⟩
  change ∑ j, (d j).term avg = ∑ j, (d' j).term (orbitTest σ f.toFun φ (g j))
  exact Finset.sum_congr rfl fun j _ =>
    (hterm j avg (orbitTest σ f.toFun φ (g j))
      (fun z => hcompare (g j) z (r j) (he j))).symm

end Langlands.Shimura.CentralSimpleUnitaryData
