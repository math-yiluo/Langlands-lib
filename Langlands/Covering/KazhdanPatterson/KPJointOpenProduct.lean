import Langlands.Covering.KazhdanPatterson.KPArchProductAction
import Langlands.Covering.KazhdanPatterson.KPJointTestIntegral
import Langlands.TraceFormula.RestrictedTensor.Projection
import Mathlib.MeasureTheory.Integral.Pi

/-! # Products on an open subgroup and the outside fixed projection -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.HarmonicAnalysis
open Langlands.TraceFormula.RestrictedTensor KPArchRadial

/-- Product coordinates allowing a compact kernel and an open image. -/
structure kpJointOpenProduct (U G Y : Type) [Group U] [Group G] [Group Y]
    [TopologicalSpace U] [TopologicalSpace G] [TopologicalSpace Y] where
  hom : U × G →* Y
  proper : IsProperMap hom
  isOpen : IsOpen (hom.range : Set Y)

namespace kpJointOpenProduct
variable {U G Y E : Type} [Group U] [Group G] [Group Y]
    [TopologicalSpace U] [TopologicalSpace G] [TopologicalSpace Y]
    (q : kpJointOpenProduct U G Y)
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The surjective product map onto the open image. -/
def assembly : ProductAssembly U G q.hom.range where
  hom := q.hom.rangeRestrict
  proper := isProperMap_of_comp_of_inj (q.proper.continuous.subtype_mk _)
    continuous_subtype_val q.proper Subtype.val_injective
  onto := q.hom.rangeRestrict_surjective

private theorem range_haar [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    (η : Measure Y) [η.IsHaarMeasure] : (η.comap q.hom.range.subtype).IsHaarMeasure :=
  IsHaarMeasure.comap (mH := inferInstance) η (f := q.hom.range.subtype)
    q.isOpen.isOpenEmbedding_subtypeVal

variable [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]
    [CompactSpace U] (μ : Measure U) [μ.IsHaarMeasure]

omit [SecondCountableTopology U] in
theorem average [IsProbabilityMeasure μ] (τ : U →* E →L[ℂ] E)
    (hn : ∀ u x, ‖τ u x‖ = ‖x‖) (x : E) (hc : Continuous fun u => τ u x) :
    (∫ u, τ u x ∂μ) = fixedProjection τ x := by
  have hi : Integrable (fun u => τ u x) μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfix : (∫ u, τ u x ∂μ) ∈ fixedSubspace τ := by
    intro v
    rw [← (τ v).integral_comp_comm hi]
    simpa only [map_mul, mul_apply_eq_comp] using
      (integral_mul_left_eq_self (μ := μ) (fun u => τ u x) v)
  have hp (u : U) : fixedProjection τ (τ u x) = fixedProjection τ x :=
    DFunLike.congr_fun (fixedProjection_act hn u) x
  rw [← fixedProjection_eq_self τ hfix, ← (fixedProjection τ).integral_comp_comm hi]
  simp [hp]

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [IsTopologicalGroup Y] [MeasurableSpace Y] [BorelSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    (m : Measure G) (η : Measure Y) [m.IsHaarMeasure] [η.IsHaarMeasure]

/-- Factor relating product Haar to ambient Haar restricted to the open range. -/
def scale : ℝ :=
  letI : LocallyCompactSpace q.hom.range := q.isOpen.locallyCompactSpace
  letI := q.range_haar η
  q.assembly.scale μ m (η.comap q.hom.range.subtype)

omit [SecondCountableTopology U] [CompactSpace U] [SecondCountableTopology Y] in
theorem scale_pos : 0 < q.scale μ m η := by
  let : LocallyCompactSpace q.hom.range := q.isOpen.locallyCompactSpace
  let := q.range_haar η
  exact q.assembly.scale_pos μ m (η.comap q.hom.range.subtype)

/-- For a weight supported on the open image and constant along the compact
factor, integral over that factor gives the fixed projection. -/
theorem integral [IsProbabilityMeasure μ] (ρ : Y →* E →L[ℂ] E)
    (hn : ∀ y x, ‖ρ y x‖ = ‖x‖) (hc : ∀ x, Continuous fun y => ρ y x)
    (k : Y → ℂ) (hk : Continuous k) (hs : ∀ y, k y ≠ 0 → y ∈ q.hom.range)
    (b : G → ℂ) (hb : Integrable b m) (he : ∀ u g, k (q.hom (u,g)) = b g) (x : E) :
    (∫ g, b g • ρ (q.hom (1,g))
      (fixedProjection (ρ.comp (q.hom.comp (MonoidHom.inl U G))) x) ∂m) =
    (q.scale μ m η : ℂ) • ∫ y, k y • ρ y x ∂η := by
  let : LocallyCompactSpace q.hom.range := q.isOpen.locallyCompactSpace
  let := q.range_haar η
  let : SecondCountableTopology q.hom.range := q.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let τ := ρ.comp (q.hom.comp (MonoidHom.inl U G))
  have ha : (∫ u, τ u x ∂μ) = fixedProjection τ x :=
    average μ τ (fun _ => hn _) x ((hc x).comp
      (q.proper.continuous.comp (continuous_id.prodMk continuous_const)))
  have hr : (∫ y : q.hom.range, k y • ρ y x ∂η.comap q.hom.range.subtype) =
      ∫ y, k y • ρ y x ∂η := by
    refine (integral_subtype_comap q.isOpen.measurableSet (μ := η) (fun y => k y • ρ y x)).trans ?_
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [not_ne_iff.mp (mt (hs y) hy), zero_smul]
  rw [← hr, ← ha]
  have h := q.assembly.product_integral μ m (η.comap q.hom.range.subtype)
    (ρ.comp q.hom.range.subtype) (fun _ => hn _) (fun z => (hc z).comp continuous_subtype_val)
    (fun _ => 1) (integrable_const _) b hb (fun y => k y) (hk.comp continuous_subtype_val)
    (fun u g => (he u g).trans (one_mul _).symm) x
  simp only [one_smul] at h
  exact h

variable {S : Type} [Fintype S] [DecidableEq S] {B : S → Type} [∀ i, Group (B i)]
    [∀ i, TopologicalSpace (B i)] [∀ i, IsTopologicalGroup (B i)] [∀ i, MeasurableSpace (B i)]
    [∀ i, BorelSpace (B i)] [∀ i, SecondCountableTopology (B i)] [∀ i, LocallyCompactSpace (B i)]
    (p : kpJointOpenProduct U (∀ i, B i) Y) (ν : ∀ i, Measure (B i)) [∀ i, (ν i).IsHaarMeasure]
    [∀ i, SigmaFinite (ν i)]

/-- The scaled adelic integral acts by the local test operators on outside invariants.
The comparison with the local maps can take place in a larger group. -/
theorem test_product [IsProbabilityMeasure μ] {A : Type} [Group A] (ι : Y →* A)
    (π : A →* E →L[ℂ] E) (hn : ∀ a x, ‖π a x‖ = ‖x‖)
    (hc : ∀ x, Continuous fun y => π (ι y) x) (j : ∀ i, B i →* A)
    (hj : ∀ i x, Continuous fun g => π (j i g) x)
    (hsingle : ∀ i z, ι (p.hom (1, Pi.mulSingle i z)) = j i z)
    (k : Y → ℂ) (hk : Continuous k) (hs : ∀ y, k y ≠ 0 → y ∈ p.hom.range)
    (f : ∀ i, SchwartzBruhat (B i)) (he : ∀ u g, k (p.hom (u,g)) = ∏ i, f i (g i)) (x : E) :
    kpFiniteTestProduct ν π j hn hj f
      (fixedProjection ((π.comp ι).comp (p.hom.comp (MonoidHom.inl _ _))) x) =
    (p.scale μ (Measure.pi ν) η : ℂ) • ∫ y, k y • π (ι y) x ∂η := by
  rw [kpFiniteTestProduct.integral π j hn hj f _ ν
    (ι.comp (p.hom.comp (MonoidHom.inr _ _))) hsingle]
  exact p.integral μ (Measure.pi ν) η (π.comp ι) (fun _ => hn _) hc k hk hs _
    (Integrable.fintype_prod_dep (f := fun i => ⇑(f i)) (fun i => (f i).integrable (ν i))) he x

end kpJointOpenProduct
end Langlands.KazhdanPatterson
