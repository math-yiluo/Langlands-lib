import Langlands.Representation.CuspidalInduction.PlaneStep
import Langlands.Representation.CuspidalInduction.Displacement
import Langlands.Representation.CuspidalInduction.ChartGeneration

/-! The same weak chart equation supplies the strict slices, the
strong segment hypothesis of geometries_of_lift and the apartment
generation needed at an arbitrary prescribed splitting level. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace CuspidalInduction.RootMotion
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {Z : P.CentralizerFiltration}
    [TopologicalSpace P.ReducedBuilding]
    (D : DepthGeometry (rationalPoints G) P.ReducedBuilding)
    (weak : ∀ x r, D.J (P.apartmentMap x) r = Z.moyPrasad x r)
    (pair : ∀ x y : P.ReducedBuilding, ∃ (g : rationalPoints G) (a b : P.Apartment),
      x = g • P.apartmentMap a ∧ y = g • P.apartmentMap b)
include weak

theorem chart_slice (A : RootData Z) (blocks : BlocksOrdered P) (r : ℝ≥0) :
    Slice P Z r (fun x => D.K x r) := by
  refine ⟨A,blocks,fun x => strict_chart D weak x r,fun x => ?_⟩
  rw [← strict_chart D weak]
  exact D.compact _ _

include pair

theorem Exchange.inside (ex : Exchange Z)
    (seg : P.ReducedBuilding → P.ReducedBuilding → Set P.ReducedBuilding)
    (straight : ∀ g : rationalPoints G, ∀ a b, ∀ y ∈ seg (g • P.apartmentMap a)
      (g • P.apartmentMap b), ∃ t ∈ Set.Icc (0:ℝ) 1,
        y = g • P.apartmentMap (AffineMap.lineMap a b t))
    (s : ℝ≥0) (x z : P.ReducedBuilding) (y : P.ReducedBuilding) (hy : y ∈ seg x z) :
    Along (D.K x s ⊓ D.K y s) (D.K y s) (D.K z s ⊓ D.K y s) := by
  obtain ⟨g,a,b,rfl,rfl⟩ := pair x z
  obtain ⟨t,ht,rfl⟩ := straight g a b y hy
  exact ex.building_along D weak g a b s ht

open Cover in
theorem fixed_unique {κ E V : Type*} [Field κ] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] [AddCommGroup V] [Module κ V]
    {q : E →* rationalPoints G} (ext : Extension q) {χ : q.ker →* κˣ}
    {π : Representation κ E V} (sm : IsSmooth π) (irr : π.IsIrreducible)
    (gen : Genuine χ π) {p : ℕ} (hp : (p : κ) ≠ 0) {s : ℝ≥0}
    (pro : ∀ x, IsProPSubgroup p (D.K x s))
    {j l : SectionAt q (fun x => D.K x s)} (hj : Appears j π) (hl : Appears l π) : j = l := by
  let _ : Smooth G.X.hom := P.isConnectedReductive.smooth
  let _ : T2Space F := BruhatTits.localField_t2Space F
  let _ : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact unique_at ext sm irr gen hp pro (fun x => D.isOpen x s) (fun g x => D.conj g x s)
    P.apartmentMap pair (chart_generation D Z (strict_chart D weak) s) hj hl

end CuspidalInduction.RootMotion
