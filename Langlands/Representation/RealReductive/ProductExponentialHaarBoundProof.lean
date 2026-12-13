import Langlands.Representation.RealReductive.ProductExponentialHaarBoundStatement
import Langlands.Geometry.Manifold.LinearLieGroup.HaarPullback

open MeasureTheory Set Topology Metric Filter Langlands.LinearLieGroup
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- The same local upper bound works at every group element by left invariance. -/
theorem productExponentialHaarBound
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace G] [BorelSpace G] :
    ProductExponentialHaarBoundStatement R := by
  intro μ hμ m b
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have := moduleNormedRing_completeSpace A
  let : MeasurableSpace R.toUnits.range := borel _
  have : BorelSpace R.toUnits.range := ⟨rfl⟩
  let ν := μ.map R.rangeEquiv
  have : ν.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ R.rangeEquiv
  let P := R.isExpLieAlgebra.prodExp (d := m) b
  have he (T : Set (Fin m → ℝ)) : R.rangeEquiv ⁻¹' (P '' T) = R.prodExpG b '' T := by
    ext g
    simp only [mem_preimage, mem_image, P, ← R.rangeEquiv_prodExpG, R.rangeEquiv.injective.eq_iff]
  have hp : Continuous (R.prodExpG b) := by
    rw [R.rangeEquiv.toHomeomorph.isEmbedding.continuous_iff]
    change Continuous (R.rangeEquiv ∘ R.prodExpG b)
    simp only [Function.comp_def, R.rangeEquiv_prodExpG]
    exact R.isExpLieAlgebra.continuous_prodExp _
  obtain ⟨r, ρ, c, _, hr, hρ, hpos, _, hleft, _, _, _, hd⟩ :=
    R.isExpLieAlgebra.exists_isChartDensity_prodExp ν b
  let K := ρ 0 + 1
  have hk : ρ 0 < K := lt_add_one _
  refine ⟨K, (hpos _ (mem_ball_self hr)).trans hk, fun x => ?_⟩
  dsimp only
  refine ⟨continuous_const.mul hp, by simp, ?_, ?_⟩
  · intro U hu
    obtain ⟨s, _, hs, _, _, hopen⟩ := R.isExpLieAlgebra.exists_prodExp_measure_real ν b
    obtain ⟨V, hv, ho, h0⟩ := _root_.mem_nhds_iff.mp (inter_mem hu (ball_mem_nhds _ hs))
    have hpo : IsOpen (R.prodExpG b '' V) := by
      rw [← he]
      exact (hopen V ho (hv.trans inter_subset_right)).1.preimage R.rangeEquiv.continuous
    have hx : IsOpen ((fun t => x * R.prodExpG b t) '' V) := by
      rw [show (fun t => x * R.prodExpG b t) = (fun g => x * g) ∘ R.prodExpG b from rfl,
        image_comp, Set.image_mul_left]
      exact hpo.preimage (continuous_const.mul continuous_id)
    exact mem_of_superset (hx.mem_nhds ⟨0, h0, by simp⟩)
      (image_mono (hv.trans inter_subset_left))
  · refine ⟨ball 0 r ∩ {t | ρ t < K}, inter_mem (ball_mem_nhds _ hr)
      (hρ.continuousAt (gt_mem_nhds hk)), ?_⟩
    intro T ht hm
    have hi : InjOn P T := fun a ha b' hb he' => by
      rw [← (hleft a (ht ha).1).2, ← (hleft b' (ht hb).1).2]
      exact congrArg c he'
    have hmap : ν (P '' T) = μ (R.prodExpG b '' T) := by
      rw [← he]
      exact R.rangeEquiv.toHomeomorph.toMeasurableEquiv.map_apply _
    rw [show (fun t => x * R.prodExpG b t) = (fun g => x * g) ∘ R.prodExpG b from rfl,
      image_comp, Set.image_mul_left, measure_preimage_mul, ← hmap,
      hd T (ht.trans inter_subset_left) hm hi, ← setLIntegral_const]
    exact setLIntegral_mono' hm fun t h => ENNReal.ofReal_le_ofReal (ht h).2.le

end Langlands.RealReductive
