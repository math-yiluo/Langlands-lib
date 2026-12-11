import Langlands.Global.SplitCoverLeftCosetProjection
import Langlands.Representation.RealReductive.CartanEvenFourierCoefficient
import Langlands.Representation.RealReductive.RhoCoverCharacterDescent
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # The projection of Cartan ρ-cover Haar measure -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory _root_.Topology

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))

theorem continuous_rhoCoverProjection : Continuous (R.rhoCoverProjection 𝔥 Φ) :=
  continuous_fst.comp continuous_subtype_val

theorem isOpenMap_rhoCoverProjection : IsOpenMap (R.rhoCoverProjection 𝔥 Φ) := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨s, hs, hsx, hsc⟩ := exists_rhoCoverLift_continuousAt x
  have hsxU : s x.val.1 ∈ U := by rwa [hsx]
  have hU' : s ⁻¹' U ∈ 𝓝 x.val.1 := hsc.preimage_mem_nhds (hU.mem_nhds hsxU)
  exact Filter.mem_of_superset hU' fun h hh => ⟨s h, hh, hs h⟩

theorem isProperMap_rhoCoverProjection : IsProperMap (R.rhoCoverProjection 𝔥 Φ) := by
  refine Langlands.Global.isProperMap_groupHom_of_finiteKernel
    (continuous_rhoCoverProjection Φ) (isOpenMap_rhoCoverProjection Φ)
    (R.rhoCoverProjection_surjective 𝔥 Φ) ?_
  refine (Set.finite_singleton (1 : R.rhoCover 𝔥 Φ)).insert rhoCoverDeck |>.subset ?_
  intro x hx
  have hBase : x.val.1 = 1 := MonoidHom.mem_ker.mp hx
  have hSquare : x.val.2 ^ 2 = (1 : ℂˣ) ^ 2 := by
    rw [(R.mem_rhoCover 𝔥).mp x.2, hBase, map_one, one_pow]
  rcases Units.sq_eq_sq_iff_eq_or_eq_neg.mp hSquare with h | h
  · exact Set.mem_insert_of_mem _ (Subtype.ext (Prod.ext hBase h))
  · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext (Prod.ext hBase h)))

/-- Haar measure on a Cartan ρ-cover pushes forward to Haar measure on the Cartan subgroup. -/
theorem isHaarMeasure_map_rhoCoverProjection :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μ : Measure (R.rhoCover 𝔥 Φ)) [μ.IsHaarMeasure],
      (Measure.map (R.rhoCoverProjection 𝔥 Φ) μ).IsHaarMeasure := by
  let : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
  let : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
  intro μ _
  let : T2Space G := R.t2Space
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  exact Measure.isHaarMeasure_map μ (R.rhoCoverProjection 𝔥 Φ)
    (continuous_rhoCoverProjection Φ) (R.rhoCoverProjection_surjective 𝔥 Φ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_rhoCoverProjection Φ)).2

end Langlands.RealReductive.RealReductiveGroup
