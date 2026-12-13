import Langlands.Analysis.Local.WeilFibreNormalization
import Langlands.Analysis.Local.WeilFibreKernel
import Langlands.BaseChange.Unitary.SimilitudeChartClassPieces

/-! # Constructing the quotient measures on a multiplier chart -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A]
  [TopologicalSpace P] [IsTopologicalGroup P]

/-- Conjugation identifies the intersection in the ambient centralizer
with the stabilizer in the chart at any lift. -/
def chartFibreEquiv (J : Subgroup P) [J.Normal] (τ : P →* P) (x g : P) :
    J.subgroupOf (twistedCentralizer τ x) ≃ₜ* chartFibreCentralizer J τ x g where
  toFun t := ⟨⟨g⁻¹ * t.val.val * g, Subgroup.Normal.conj_mem' (H := J) inferInstance t.val.val t.property g⟩,
    (conj_mem_twistedCentralizer_iff τ g x _).mpr t.val.property⟩
  invFun j := ⟨⟨g * j.val.val * g⁻¹, (conj_mem_twistedCentralizer_iff τ g x _).mp (by
    rw [show g⁻¹ * (g * j.val.val * g⁻¹) * g = j.val.val by group]
    exact j.property)⟩, Subgroup.Normal.conj_mem (H := J) inferInstance j.val.val j.val.property g⟩
  left_inv t := Subtype.ext (Subtype.ext (by
    change g * (g⁻¹ * t.val.val * g) * g⁻¹ = t.val.val
    group))
  right_inv j := Subtype.ext (Subtype.ext (by
    change g⁻¹ * (g * j.val.val * g⁻¹) * g = j.val.val
    group))
  map_mul' t s := Subtype.ext (Subtype.ext (by
    change g⁻¹ * (t.val.val * s.val.val) * g = (g⁻¹ * t.val.val * g) * (g⁻¹ * s.val.val * g)
    group))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable [MeasurableSpace P] [BorelSpace P] [TopologicalSpace A] [IsTopologicalGroup A]
  (ν : P →* A) (C : Subgroup A) (K : Subgroup P) (τ : P →* P) (x : P)
  (μP : Measure P) (μT : Measure (twistedCentralizer τ x))

private local instance (ν : P →* A) (C : Subgroup A) : MeasurableSpace (ChartMultiplierQuotient ν C) :=
  borel _

private local instance (ν : P →* A) (C : Subgroup A) : BorelSpace (ChartMultiplierQuotient ν C) :=
  ⟨rfl⟩

variable {ν C K τ x μP μT}

/-- A chart disintegration obtained from two Weil projections. -/
def ChartOrbitalDisintegration.IsFibration
    (M : ChartOrbitalDisintegration ν C K τ x μP μT) : Prop :=
  letI := M.intersectionHaar_right
  letI := M.ambientHaar_right
  letI := M.imageHaar_right
  ∃ _ : M.chartHaar.IsMulRightInvariant,
    IsWeilFibration (chartMultiplierProjection ν C) (C.comap ν) (twistedCentralizer τ x)
      (chartFibreCentralizer (C.comap ν) τ x) (chartFibreInclusion (C.comap ν) τ x)
      μP M.scalarHaar M.chartHaar μT M.imageHaar M.intersectionHaar
      M.ambientQuotient M.scalarQuotient M.fibreQuotient

variable (ν C K τ x μP μT) [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [T2Space (ChartMultiplierQuotient ν C)] [LocallyCompactSpace (ChartMultiplierQuotient ν C)]
  [SecondCountableTopology (ChartMultiplierQuotient ν C)]

/-- Existence of the normalized chart disintegration for a closed centralizer image. -/
theorem exists_chartOrbitalDisintegration (hν : Continuous ν) (hτ : Continuous τ)
    (hK : IsOpen (K : Set P)) (hKc : IsCompact (K : Set P))
    (hL : IsOpen (K.map (chartMultiplierProjection ν C) : Set (ChartMultiplierQuotient ν C)))
    (hY : IsClosed ((twistedCentralizer τ x).map (chartMultiplierProjection ν C) :
      Set (ChartMultiplierQuotient ν C)))
    [μP.IsHaarMeasure] [μP.IsMulRightInvariant] (hp : μP (K : Set P) = 1)
    [μT.IsHaarMeasure] [μT.IsMulRightInvariant] :
    ∃ M : ChartOrbitalDisintegration ν C K τ x μP μT, M.IsFibration := by
  let q := chartMultiplierProjection ν C
  let T := twistedCentralizer τ x
  let J := C.comap ν
  let R := chartFibreCentralizer J τ x
  have hq : Continuous q := continuous_chartMultiplierProjection hν C
  have hs : Function.Surjective q := chartMultiplierProjection_surjective ν C
  have hk : J = q.ker := (ker_chartMultiplierProjection ν C).symm
  have hJ : IsClosed (J : Set P) := by rw [hk]; exact isClosed_singleton.preimage hq
  have hT := isClosed_twistedCentralizer τ hτ x
  have hR (g : P) : IsClosed (R g : Set J) :=
    (isClosed_twistedCentralizer τ hτ _).preimage continuous_subtype_val
  have : J.Normal := by rw [hk]; infer_instance
  have : LocallyCompactSpace J := hJ.locallyCompactSpace
  have : LocallyCompactSpace T := hT.locallyCompactSpace
  have : LocallyCompactSpace (T.map q) := hY.locallyCompactSpace
  have : SecondCountableTopology J := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology T := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (T.map q) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hc : IsCompact (K.map q : Set (ChartMultiplierQuotient ν C)) := hKc.image hq
  obtain ⟨μD, μJ, hD, hiJ, hrJ, hvD, pr⟩ :=
    exists_levelWeilProjection q J μP hk hq hs (K.map q) hL hc
  obtain ⟨μY, μS, hiY, hiS, hrS, hvY, res⟩ :=
    exists_imageWeilProjection q J T μT hk hq hT hY (K.map q) hL hc
  have hv := pr.measure_openSubgroup_eq_mul hJ (⟨K, hK⟩ : OpenSubgroup P)
  change μP (K : Set P) = μJ (K.subgroupOf J : Set J) * μD (K.map q : Set _) at hv
  rw [hp, hvD, mul_one] at hv
  obtain ⟨a, ha⟩ := compatibleMeasureExists T hT μP μT
  obtain ⟨b, hb⟩ := compatibleMeasureExists (T.map q) hY μD μY
  let e := chartFibreEquiv J τ x
  choose μR hiR hrR ω he hω using fun g => exists_compatible_map_equiv (R g) μJ (hR g) (e g) μS
  have hf : IsWeilFibration q J T R (chartFibreInclusion J τ x) μP μD μJ μT μY μS a b ω := by
    refine ⟨hq, hs, hk, hT, hY, ha, hb, pr, res, fun _ _ => rfl, hR, fun g => ?_⟩
    exact ⟨μR g, hiR g, hrR g, e g, fun _ => rfl, he g, hω g⟩
  obtain ⟨l, hl⟩ := ((leftQuotient_isOpenQuotientMap (T.map q)).surjective.comp hs).hasRightInverse
  obtain ⟨s, f, hf', hfe, hfm⟩ := res
  refine ⟨⟨μJ, μD, μY, μS, s, b, a, μR, ω, l, hl, hiJ, hv.symm, hD, hvD, hiY, hvY,
    hiS, hrS, inferInstance, inferInstance, hiR, hrR, hf', ⟨f, fun t => congrArg Subtype.val (hfe t), hfm⟩,
    fun g => ⟨e g, fun _ => rfl, he g⟩, hb, ha, hω, hf.integral_formula_compact l hl⟩,
    hrJ, hf⟩

end Langlands.BaseChange.Unitary
