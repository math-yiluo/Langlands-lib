import Langlands.Geometry.Building.NormalizerAffineRootAction
import Langlands.Representation.CuspidalInduction.DepthCuts
import Langlands.Geometry.Building.RootReflectionConjugation
import Langlands.Geometry.Building.FacetClosureLipschitz

/-! The signed arrangement is locally finite, recovers the ordinary
facets at zero and is preserved by the actual normalizer. No reflection
condition is imposed on the translated hyperplanes. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

variable {L : List ℝ≥0} {x y : D.Apartment}

theorem zero_subset (hz : 0 ∈ L) : D.affineRoots ⊆ cuts D L := by
  intro ψ hψ
  refine ⟨0,hz,ψ,D.apartment.affineRoots_subset_extendedAffineRoots hψ,?_⟩
  ext a
  change ψ a = ψ a - (0:ℝ)
  rw [sub_zero]

include h in
theorem zero_cell : facetRel (cuts D [0]) x y ↔ facetRel D.affineRoots x y := by
  refine ⟨fun e f hf => e _ (zero_subset (by simp) hf),?_⟩
  rintro e _ ⟨r,hr,ψ,hψ,rfl⟩
  obtain rfl := List.mem_singleton.mp hr
  change SignType.sign (ψ x - (0:ℝ)) = SignType.sign (ψ y - (0:ℝ))
  rw [sub_zero,sub_zero]
  exact D.apartment.sign_eq_of_extendedAffineRoot
    h.data.apartment.mem_or_two_smul_mem e hψ

include h in
theorem cut_bounded (L : List ℝ≥0) (x : D.Apartment)
    (b : Module.Dual ℝ (TranslationSpace D.i) → ℝ) :
    {f | f ∈ cuts D L ∧ |f x| ≤ b f.linear}.Finite := by
  let A := D.apartment.extendedAffineRoots
  let S := fun r : ℝ≥0 => {ψ | ψ ∈ A ∧ |ψ x| ≤ b ψ.linear + (r:ℝ)}
  have fin (r : ℝ≥0) : (S r).Finite :=
    h.data.apartment.isAffineRootSystem_extendedAffineRoots.finite_bounded_at x
      (fun a => b a + r)
  refine ((List.finite_toSet L).biUnion fun r _ =>
    (fin r).image (fun ψ => ψ - AffineMap.const ℝ _ (r:ℝ))).subset ?_
  rintro _ ⟨⟨r,hr,ψ,hψ,rfl⟩,bound⟩
  refine Set.mem_biUnion hr ⟨ψ,⟨hψ,?_⟩,rfl⟩
  have lin : (ψ - AffineMap.const ℝ _ (r:ℝ)).linear = ψ.linear := by
    change ψ.linear - 0 = _
    rw [sub_zero]
  rw [lin] at bound
  change |ψ x - (r:ℝ)| ≤ b ψ.linear at bound
  calc
    |ψ x| = |ψ x - (r:ℝ) + (r:ℝ)| := by rw [sub_add_cancel]
    _ ≤ |ψ x - (r:ℝ)| + |(r:ℝ)| := abs_add_le _ _
    _ ≤ b ψ.linear + (r:ℝ) := by rw [abs_of_nonneg r.coe_nonneg]; exact add_le_add_left bound _

include h in
theorem cut_near (L : List ℝ≥0) (x : D.Apartment) :
    ∀ᶠ y in 𝓝 x, x ∈ facetClosure (cuts D L) y :=
  eventually_mem_facetClosure (cut_bounded h L) x

theorem extended_move (n : normalizerPoints D.i)
    {ψ : D.Apartment →ᵃ[ℝ] ℝ} (hψ : ψ ∈ D.apartment.extendedAffineRoots) :
    D.apartment.conjugateAffineFunctional n ψ ∈ D.apartment.extendedAffineRoots := by
  obtain ⟨a, ha, hne⟩ := hψ
  refine ⟨⟨weylAction D.i n a, weylAction_mapsTo_relativeRoots D.i n a.property⟩,
    D.apartment.conjugateAffineFunctional_linear_eq_rootForm n ha, fun heq => hne ?_⟩
  change D.apartment.affineRootGroupPlus (weylAction D.i n a) (D.apartment.conjugateAffineFunctional n ψ) =
    D.apartment.affineRootGroup (weylAction D.i n a) (D.apartment.conjugateAffineFunctional n ψ) at heq
  rw [← D.apartment.conj_affineRootGroupPlus, ← D.apartment.conj_affineRootGroup] at heq
  exact Subgroup.map_injective (MulAut.conj (n : rationalPoints G)).injective heq

theorem cut_normalizer (L : List ℝ≥0) (n : normalizerPoints D.i) :
    D.normalizerAction n ∈ rootStabilizer (cuts D L) := by
  have pull (e : D.Apartment ≃ᵃ[ℝ] D.Apartment)
      (he : e ∈ rootStabilizer D.apartment.extendedAffineRoots)
      (f : D.Apartment →ᵃ[ℝ] ℝ) (hf : f ∈ cuts D L) :
      f.comp e.toAffineMap ∈ cuts D L := by
    obtain ⟨r,hr,ψ,hψ,rfl⟩ := hf
    exact ⟨r,hr,ψ.comp e.toAffineMap,(comp_mem_iff he ψ).2 hψ,AffineMap.ext fun _ => rfl⟩
  have hn : D.normalizerAction n ∈ rootStabilizer D.apartment.extendedAffineRoots :=
    by
      intro ψ
      have both : D.apartment.conjugateAffineFunctional n⁻¹ ψ ∈ D.apartment.extendedAffineRoots ↔
          ψ ∈ D.apartment.extendedAffineRoots := by
        refine ⟨fun hψ => ?_,extended_move _⟩
        simpa only [D.apartment.conjugateAffineFunctional_inv] using extended_move (n⁻¹)⁻¹ hψ
      simpa only [KPApartmentData.conjugateAffineFunctional,inv_inv] using both
  intro f
  refine ⟨fun hf => ?_,pull _ hn f⟩
  have hi := pull _ (inv_mem hn) _ hf
  have e : (f.comp (D.normalizerAction n).toAffineMap).comp
      ((D.normalizerAction n)⁻¹).toAffineMap = f :=
    AffineMap.ext fun z => congrArg f ((D.normalizerAction n).apply_symm_apply z)
  rwa [e] at hi

end CuspidalInduction.RootMotion.Actual
