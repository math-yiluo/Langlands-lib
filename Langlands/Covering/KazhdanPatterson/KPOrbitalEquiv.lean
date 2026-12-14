import Langlands.Covering.KazhdanPatterson.KPOrbitalDescent
import Langlands.HarmonicAnalysis.UnitConjugation.PowerShiftGermTransfer
import Langlands.HarmonicAnalysis.UnitConjugation.RegularDiscriminantTransport

/-! # Transport of orbital descent by an algebra equivalence -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration HarmonicAnalysis UnitConjugation

variable {F A B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B] [IsModuleTopology F B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]

/-- The transformation of tests for a change of algebra coordinates. -/
def kpOrbitalPullback (i : B ≃ₐ[F] A) : SchwartzBruhat A → SchwartzBruhat B :=
  schwartzBruhatCompHomeomorph
    { i.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap i.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap i.symm.toLinearMap }

/-- A change of algebra coordinates satisfies simultaneous orbital descent. -/
theorem kpOrbitalDescent_equiv (i : B ≃ₐ[F] A) : KPOrbitalDescent i.toAlgHom := by
  intro μA _
  have : Infinite F := by
    let : NontriviallyNormedField F := LocalGalois.localNormedField F
    infer_instance
  let Θ : Aˣ ≃ₜ* Bˣ := unitsContinuousMulEquiv i.symm.toRingEquiv
    (IsModuleTopology.continuous_of_linearMap i.symm.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap i.toLinearMap)
  refine ⟨μA.map Θ, Θ.isHaarMeasure_map μA, kpOrbitalPullback i, fun x hx => ?_⟩
  have hH (g : Aˣ) : Θ g ∈ conjugationCentralizer x ↔ g ∈ conjugationCentralizer (i x) := by
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
    change i.symm (g : A) * x = x * i.symm (g : A) ↔ _
    rw [← i.injective.eq_iff, map_mul, map_mul, i.apply_symm_apply]
  let H := conjugationCentralizer (i x)
  let J := conjugationCentralizer x
  let E := subgroupEquiv Θ hH
  refine ⟨?_, E.symm, fun g => rfl, ?_⟩
  · change i x ∈ regularSet F A at hx
    rw [mem_regularSet_iff, charpoly_adjointEndomorphism_algEquiv i x,
      lieAlgebraRank_algEquiv i] at hx
    exact (mem_regularSet_iff F x).mpr hx
  change KPOrbitalDescentAt F μA (μA.map Θ) (kpOrbitalPullback i) x (i x) E.symm
  intro _ _ μH _ _ νA hA hconv
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let νB := νA.map (cosetHomeomorph Θ hH)
  let μJ := μH.map E
  have : μJ.IsHaarMeasure := E.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E μH
  have hpres : MeasurePreserving E.symm μJ μH := by
    have he : Measurable (E : H → J) := E.continuous.measurable
    have he' : Measurable (E.symm : J → H) := E.symm.continuous.measurable
    refine ⟨he', ?_⟩
    change (μH.map E).map E.symm = μH
    rw [Measure.map_map he' he, show (E.symm : J → H) ∘ E = id from funext E.symm_apply_apply,
      Measure.map_id]
  have hB : OrbitalIntegralConverges x νB := by
    intro f
    apply (integrable_orbitalIntegrand_map_cosetHomeomorph_iff Θ hH
      (kpOrbitalPullback i.symm f) f _ νA).mpr (hconv _)
    intro g
    change f (i.symm (↑g⁻¹ * i x * ↑g)) = f (i.symm ↑g⁻¹ * x * i.symm ↑g)
    rw [map_mul, map_mul, i.symm_apply_apply]
  refine ⟨borel _, ⟨rfl⟩, μJ, inferInstance, inferInstance, νB, hB, hpres,
    isCompatible_map_cosetHomeomorph Θ hH μA μH νA hA, fun f => ?_⟩
  rw [kpLieDelta, kpLieDelta, adjointEta_algEquiv i x]
  congr 1
  apply integral_orbitalIntegrand_map_cosetHomeomorph Θ hH f (kpOrbitalPullback i f) _ νA
  intro g
  change f (↑g⁻¹ * i x * ↑g) = f (i (i.symm ↑g⁻¹ * x * i.symm ↑g))
  rw [map_mul, map_mul, i.apply_symm_apply, i.apply_symm_apply]

end Langlands.KazhdanPatterson
