import Langlands.Representation.CuspidalInduction.KPCentered
import Langlands.Representation.CuspidalInduction.CutGroups

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.KP
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G}
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

open Actual

theorem one_cut (ap : P.SatisfiesApartmentAxioms) (s : ℝ≥0) (x : P.Apartment)
    (b : Module.Dual ℝ (TranslationSpace P.i) → ℝ) :
    {f | f ∈ cuts P [s] ∧ |f x| ≤ b f.linear}.Finite := by
  have fin := ap.isAffineRootSystem_extendedAffineRoots.finite_bounded_at x
    (fun a => b a + s)
  refine (fin.image (fun ψ => ψ - AffineMap.const ℝ _ (s:ℝ))).subset ?_
  rintro _ ⟨⟨r,hr,ψ,hψ,rfl⟩,bound⟩
  obtain rfl := List.mem_singleton.mp hr
  refine ⟨ψ,⟨hψ,?_⟩,rfl⟩
  have lin : (ψ - AffineMap.const ℝ _ (r:ℝ)).linear = ψ.linear := by
    change ψ.linear - 0 = _
    rw [sub_zero]
  rw [lin] at bound
  change |ψ x - (r:ℝ)| ≤ b ψ.linear at bound
  calc
    |ψ x| = |ψ x - (r:ℝ) + (r:ℝ)| := by rw [sub_add_cancel]
    _ ≤ |ψ x - (r:ℝ)| + |(r:ℝ)| := abs_add_le _ _
    _ ≤ b ψ.linear + (r:ℝ) := by rw [abs_of_nonneg r.coe_nonneg]; exact add_le_add_left bound _

theorem one_cut_finite (ap : P.SatisfiesApartmentAxioms) (s : ℝ≥0) :
    LocallyFinite (fun c : Set.range (facet (cuts P [s])) => c.val) := by
  refine CutSpace.locally_finite _ (fun _ _ => facet_eq_of_mem) ?_
  intro x
  refine ⟨_,eventually_mem_facetClosure (one_cut ap s) x,?_⟩
  exact CutSpace.finite_star _ x (one_cut ap s x (fun _ => 0)) _
    (fun _ _ => facet_eq_facet_iff.mpr)

theorem compact_set (P : ParahoricBuildingData G) :
    ∃ C : Set P.Apartment, IsCompact C ∧
      ∀ x : P.ReducedBuilding, ∃ g : rationalPoints G, g • x ∈ P.apartmentMap '' C := by
  obtain ⟨I,fi,b,o,meets⟩ := compact_cube P
  let _ : Fintype I := Fintype.ofFinite I
  let q := (rootAnnihilator P.i).mkQ
  let L := q.comp (b.baseChange ℝ).equivFun.symm.toLinearMap
  have hc : Continuous (coordPoint b q o) :=
    L.continuous_of_finiteDimensional.vadd continuous_const
  refine ⟨Set.range (coordPoint b q o ∘ coord),isCompact_range (hc.comp coord_continuous),?_⟩
  intro x
  obtain ⟨g,r,e⟩ := meets x
  exact ⟨g,_,⟨r,rfl⟩,e.symm⟩

namespace Filtration
variable (B : Filtration P)

theorem finite (ap : P.SatisfiesApartmentAxioms) {C : Set P.Apartment} (hc : IsCompact C)
    (s : ℝ≥0) : ((fun x => B.K x s) '' (P.apartmentMap '' C)).Finite := by
  let cell := facet (cuts P [s])
  have fin := (one_cut_finite ap s).finite_nonempty_inter_compact hc
  let rep : Set.range cell → P.Apartment := fun c => c.property.choose
  apply (fin.image (fun c => B.Z.moyPrasadPlus (rep c) s)).subset
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  let i : Set.range cell := ⟨cell x,x,rfl⟩
  have he : cell (rep i) = cell x := i.property.choose_spec
  refine ⟨i,⟨x,mem_facet_self _ _,hx⟩,?_⟩
  change B.Z.moyPrasadPlus (rep i) s = B.K (P.apartmentMap x) s
  rw [B.chart]
  exact (apartment_const B.Z (List.mem_singleton_self s) (facet_eq_facet_iff.mp he)).2

end Filtration

end CuspidalInduction.RootMotion.KP
