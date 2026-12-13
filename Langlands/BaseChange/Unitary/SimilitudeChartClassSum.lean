import Langlands.Analysis.Local.WeilFibreSum
import Langlands.BaseChange.Unitary.SimilitudeChartFibration

/-! # The finite orbital sum for spherical extensions -/

noncomputable section

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2000000

open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.HarmonicAnalysis MeasureTheory MeasureTheory.Measure

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {P A : Type*} [Group P] [CommGroup A] [TopologicalSpace P]
  {ν : P →* A} {C B' : Subgroup A} {K : Subgroup P} {τ : P →* P} {x : C.comap ν}
  {f : SchwartzBruhat (C.comap ν)} {F : SchwartzBruhat P}

/-- The extension orbit evaluated on the fibre specified by `g`. -/
def chartFibreOrbit (J : Subgroup P) (τ : P →* P) (x g : P) (F : SchwartzBruhat P)
    (z : LeftQuotient (chartFibreCentralizer J τ x g)) : ℂ :=
  twistedOrbitFunction τ x (F : P → ℂ) (chartFibreInclusion J τ x g z)

/-- On a fibre meeting the chart at its lift, the extension orbit is the chart orbit. -/
theorem chartFibreOrbit_eq (hc : ChartClassIndexing ν C B' τ x)
    (hF : IsChartSphericalExtension (C.comap ν) K f F)
    {g : P} (hg : twistedConj τ g x.val ∈ C.comap ν) :
    chartFibreOrbit (C.comap ν) τ x.val g F = fun z =>
      twistedOrbitFunction τ x.val (chartTestOnProduct (C.comap ν) f)
        (chartFibreInclusion (C.comap ν) τ x.val g z) := by
  funext z
  induction z using Quotient.inductionOn with
  | h j =>
    change F (twistedConj τ (g * j.val) x.val) = chartTestOnProduct _ f _
    apply hF.apply_eq_chartTestOnProduct
    rw [hc.2.2.2.1, map_mul]
    have hsub : ν.range ⊓ C ≤ B' := le_sup_right.trans hc.2.1
    exact B'.mul_mem ((hc.2.2.2.1 g).mp hg) (hsub ⟨⟨j.val, rfl⟩, j.property⟩)

/-- The orbit of a spherical extension is invariant on the right by a twist-stable level. -/
theorem orbit_rightTranslate_of_extension [IsTopologicalGroup P] (hF : IsChartSphericalExtension (C.comap ν) K f F)
    (hτK : ∀ k ∈ K, τ k ∈ K) (y : P) (k : P) (hk : k ∈ K)
    (z : LeftQuotient (twistedCentralizer τ y)) :
    twistedOrbitFunction τ y (F : P → ℂ) (rightTranslate _ k z) =
      twistedOrbitFunction τ y (F : P → ℂ) z := by
  induction z using Quotient.inductionOn with
  | h g =>
    change F (twistedConj τ (g * k) y) = F (twistedConj τ g y)
    rw [← twistedConj_mul]
    exact (hF.spherical.2 ⟨τ k, hτK k hk⟩ _).trans (hF.spherical.1 ⟨k⁻¹, K.inv_mem hk⟩ _)

variable [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P]
  [TopologicalSpace A] [IsTopologicalGroup A]

private local instance (ν : P →* A) (C : Subgroup A) : MeasurableSpace (ChartMultiplierQuotient ν C) :=
  borel _

private local instance (ν : P →* A) (C : Subgroup A) : BorelSpace (ChartMultiplierQuotient ν C) :=
  ⟨rfl⟩

variable [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P]
  [T2Space (ChartMultiplierQuotient ν C)] [LocallyCompactSpace (ChartMultiplierQuotient ν C)]
  [SecondCountableTopology (ChartMultiplierQuotient ν C)]
  {μP : Measure P} {μT : Measure (twistedCentralizer τ x.val)}
  [μP.IsHaarMeasure] [μP.IsMulRightInvariant] [μT.IsHaarMeasure]

/-- Disintegration gives the chart sum for every integrable spherical extension
with the indicated scalar support and separation of classes. -/
theorem ChartOrbitalDisintegration.IsFibration.classSum
    {M : ChartOrbitalDisintegration ν C K τ x.val μP μT} (hM : M.IsFibration)
    (hc : ChartClassIndexing ν C B' τ x) (hν : Continuous ν) (hτ : Continuous τ)
    (hτK : ∀ k ∈ K, τ k ∈ K) (ho : IsOpen (K : Set P)) (hk : IsCompact (K : Set P))
    (hL : IsOpen (K.map (chartMultiplierProjection ν C) : Set (ChartMultiplierQuotient ν C)))
    (hsep : B' ⊓ K.map ν ≤ (twistedCentralizer τ x.val).map ν ⊔ (ν.range ⊓ C))
    (hF : IsChartSphericalExtension (C.comap ν) K f F)
    (hs : ∀ g, F (twistedConj τ g x.val) ≠ 0 → ν g ∈ B' ⊔ K.map ν)
    (hi : Integrable (twistedOrbitFunction τ x.val (F : P → ℂ)) M.ambientQuotient) :
    ChartOrbitalClassSum M f F := by
  have := M.ambientHaar_right
  have := M.intersectionHaar_right
  have := M.imageHaar_right
  have := M.intersectionHaar_isHaar
  have := M.imageHaar_isHaar
  have := M.chartHaar_isHaar
  have := M.scalarHaar_isHaar
  obtain ⟨hr, W⟩ := hM
  intro m r hr'
  let T := twistedCentralizer τ x.val
  let piece := fun i => chartClassPiece ν C K T (r i)
  let U : OpenSubgroup P := ⟨K, ho⟩
  have : T2Space (ChartOrbitalBase ν C T) := leftQuotient_t2Space _ W.closedY
  have hp (i) : IsCompact (piece i) := isCompact_chartClassPiece hν C hk (r i)
  have hm (i) : MeasurableSet (piece i) := (hp i).measurableSet
  have hv (i) : M.scalarQuotient (piece i) = 1 :=
    W.measure_fibreLevelPiece K hL M.unitImage_volume M.imageUnit_volume (r i)
  have hd := pairwiseDisjoint_chartClassPiece ν C B' K τ x hc hsep hr'
  have hsup := fun g h => mem_iUnion_chartClassPiece ν C B' K τ x hc hr' g (hs g h)
  have hf : Continuous (twistedOrbitFunction τ x.val (F : P → ℂ)) := by
    apply (leftQuotient_isOpenQuotientMap T).isQuotientMap.continuous_iff.mpr
    exact F.continuous.comp ((continuous_id.inv.mul continuous_const).mul hτ)
  have hinv := orbit_rightTranslate_of_extension hF hτK x.val
  refine ⟨fun i => ⟨hp i, hm i, hv i⟩, hd, hsup, hi, fun i => ?_, ?_⟩
  · dsimp only
    rw [← chartFibreOrbit_eq hc hF (hr'.1 i)]
    exact W.integrable_fibre U M.chartLevel_volume hf.measurable hi hinv (r i) (hm i) (hv i)
  · refine (W.integral_eq_sum M.lift M.lift_spec U M.chartLevel_volume hf.measurable hi hinv r
      hm hv hd hsup).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← chartFibreOrbit_eq hc hF (hr'.1 i)]
    rfl

end Langlands.BaseChange.Unitary
