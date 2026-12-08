import Langlands.Shimura.PEL.HarrisKottwitzGeometricStabilization
import Langlands.Shimura.PEL.HarrisKottwitzHeckeIntegration
import Langlands.Shimura.PEL.HarrisKottwitzProductTraceMeasure
import Langlands.TraceFormula.SplitOrbitalMatching

/-! # Harris compact traces with equal real stable orbital integrals -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj NNReal Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.LevelHecke

/-- The compactly supported locally constant test associated to a level Hecke element. -/
def toSchwartzBruhat {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (K : CompactOpenLevel G) (a : LevelHeckeAlgebra ℂ K.subgroup) :
    Langlands.HarmonicAnalysis.SchwartzBruhat G :=
  ⟨toComplexFunction a, isLocallyConstant_toComplexFunction K.openSubgroup.isOpen a,
    hasCompactSupport_toComplexFunction K.isCompact a⟩

end Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis.OperatorIdeals Langlands.BaseChange
  Langlands.CentralSimple
  Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.QuotientIntegration
  Langlands.TraceFormula
open Langlands.HarmonicAnalysis (SchwartzBruhat)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Gr" => (s).Points ℝ
local notation "G₁" => normOne s
local notation "Gf" => (s).FiniteAdelicPoints
local notation "H" => QuotientPoints s
local notation "Γ" => KottwitzGlobal.rationalSubgroup s
local notation "Ga" => AdelicGroupPoints ℚ G

local instance compactTraceFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance compactTraceFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The finite Haar factor of the canonical quotient measure can be chosen
bi-invariant and of volume one at the chosen compact open level. -/
theorem exists_biinvariant_normOneQuotientPointsProductHaar
    (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (m₁ : Measure G₁) [m₁.IsHaarMeasure] (K : CompactOpenLevel Gf) :
    ∃ (mf : Measure Gf) (c : ℝ≥0),
      mf.IsHaarMeasure ∧ mf.IsMulRightInvariant ∧ mf (K.subgroup : Set Gf) = 1 ∧ c ≠ 0 ∧
      (Measure.map (fun x : G₁ × Gf => (x : H)) (m₁.prod mf) : Measure H) =
        c • D.normOneQuotientPointsHaar hD hG := by
  let := D.finite_rat
  let : T2Space G₁ := t2Space_normOne s
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne s
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne s
  let : SecondCountableTopology Gf := D.secondCountableTopology_finiteAdelicPoints hD hG
  obtain ⟨mf, c, hmf, hK, hc, hp, hm⟩ :=
    D.exists_normOneQuotientPointsProductHaar hD hG m₁ inferInstance K.subgroup
      K.isCompact K.openSubgroup.isOpen
  let : mf.IsHaarMeasure := hmf
  let e : (G₁ × Gf) ≃ₜ* H := ContinuousMulEquiv.refl _
  let m : Measure H := Measure.map e (m₁.prod mf)
  let : m.IsMulRightInvariant := hp.isMulRightInvariant
  have hm' : m.map e.symm = m₁.prod mf := by
    have he : Measurable (e : G₁ × Gf → H) := e.continuous.measurable
    have hi : Measurable (e.symm : H → G₁ × Gf) := e.symm.continuous.measurable
    change (Measure.map e (m₁.prod mf)).map e.symm = m₁.prod mf
    rw [Measure.map_map hi he]
    rw [show (e.symm : H → G₁ × Gf) ∘ e = id from funext e.symm_apply_apply, Measure.map_id]
  let : (m₁.prod mf).IsMulRightInvariant := hm' ▸ isMulRightInvariant_map e.symm m
  obtain ⟨B, hBc, hBn⟩ := exists_compact_mem_nhds (1 : G₁)
  have hmf' : mf.IsMulRightInvariant :=
    isMulRightInvariant_snd_of_prod m₁ mf B hBc.isClosed.measurableSet
      (m₁.measure_pos_of_mem_nhds hBn).ne' hBc.measure_lt_top.ne
  exact ⟨mf, c, hmf, hmf', hK, hc, hm⟩

set_option maxHeartbeats 2400000 in
/-- Two adelic extensions of real tests with equal stable orbital integrals have
equal compact traces for a shared finite test. The Haar measure on the actual
adelic quotient may differ from the product measure by one positive scalar. -/
theorem canonicalIntegratedAction_trace_eq_of_stableOrbitalIntegrals
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    (hrep : NumberFieldUnitaryConjugateRepresentativesStatement.{0})
    (hD : D.IsDivision) (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (hG : IsConnectedReductive G)
    (m₁ : Measure G₁) [m₁.IsHaarMeasure] (mf : Measure Gf) [mf.IsHaarMeasure]
    [mf.IsMulRightInvariant]
    {c : ℝ≥0} (hc : c ≠ 0)
    (hm : (Measure.map (fun x : G₁ × Gf => (x : H)) (m₁.prod mf) : Measure H) =
      c • D.normOneQuotientPointsHaar hD hG)
    {χ : Subgroup.center Gr →* ℂˣ} (f₁ f₂ : TestFunction s χ) (φ : SchwartzBruhat Gf)
    (hstable : ∀ x : Gr, IsSemisimple D C x → ∀ M : StableClassMeasures D C m₁ x,
      M.densityScale = 1 →
        stableOrbitalIntegral D C M f₁.toFun = stableOrbitalIntegral D C M f₂.toFun)
    (ψ₁ ψ₂ : Ga → ℂ) (hψ₁ : IsAdelicTestFunction ℚ G ψ₁) (hψ₂ : IsAdelicTestFunction ℚ G ψ₂)
    (hψ₁I : Integrable ψ₁ (Measure.haar : Measure Ga))
    (hψ₂I : Integrable ψ₂ (Measure.haar : Measure Ga))
    (havg₁ : ∀ x : normOneSubgroup ℚ G,
      let y := D.normOneAdelicPointsContinuousEquiv hD hG x
      canonicalNormOneAverage ℚ G hG ψ₁ x = f₁.toFun y.1.val * finiteWeightedTest s χ φ y.2)
    (havg₂ : ∀ x : normOneSubgroup ℚ G,
      let y := D.normOneAdelicPointsContinuousEquiv hD hG x
      canonicalNormOneAverage ℚ G hG ψ₂ x = f₂.toFun y.1.val * finiteWeightedTest s χ φ y.2) :
    operatorTrace (canonicalIntegratedAction ℚ G hG ψ₁ hψ₁I) =
      operatorTrace (canonicalIntegratedAction ℚ G hG ψ₂ hψ₂I) := by
  let : SecondCountableTopology Gf := D.secondCountableTopology_finiteAdelicPoints hD hG
  let : DiscreteTopology Γ := D.rationalSubgroup_discreteTopology hD hG
  let : CompactSpace (NormOneRationalQuotient ℚ G) := (D.compactNormOneRationalQuotients hD).2
  let : CompactSpace (LeftQuotient Γ) := (D.normOneRationalQuotientHomeomorph hD hG).compactSpace
  obtain ⟨_, S₁, _, h₁⟩ := D.canonicalIntegratedAction_eq_geometricSide hD hG f₁ φ ψ₁ hψ₁ hψ₁I havg₁
  obtain ⟨_, S₂, _, h₂⟩ := D.canonicalIntegratedAction_eq_geometricSide hD hG f₂ φ ψ₂ hψ₂ hψ₂I havg₂
  have compare (m : Measure H) (T₁ : GeometricSide s m f₁.toFun φ)
      (T₂ : GeometricSide s m f₂.toFun φ)
      (he : m = (Measure.map (fun x : G₁ × Gf => (x : H)) (m₁.prod mf) : Measure H)) :
      T₁.value = T₂.value := by
    subst m
    exact GeometricSide.value_eq_of_stableOrbitalIntegrals D C hcovol horders hrep hD hrank
      m₁ mf T₁ T₂ hstable
  have h := compare _ (S₁.rescaleAmbient hc) (S₂.rescaleAmbient hc) hm.symm
  rw [GeometricSide.rescaleAmbient_value, GeometricSide.rescaleAmbient_value] at h
  rw [h₁, h₂]
  exact mul_left_cancel₀ (by exact_mod_cast hc) h

end Langlands.Shimura.CentralSimpleUnitaryData
