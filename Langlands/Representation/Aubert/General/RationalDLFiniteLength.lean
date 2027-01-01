import Langlands.Representation.Aubert.General.RationalDLTotal

/-! # Finiteness of each Deligne–Lusztig cohomology group -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical
open CategoryTheory CategoryTheory.Limits

universe uG uI uV uC vC
namespace Langlands.SmoothRep

/-- Assemble retractions along the inclusions and projections of a finite decomposition. -/
def fromBlockRetracts {G : Type uG} [Group G] [TopologicalSpace G]
    {J : Type uI} [Fintype J] [DecidableEq J]
    {P : J → ObjectProperty (SmoothRep.{0,uG,uV} ℂ G)} (hP : Renard.IsCategoryDecomposition P)
    {C : Type uC} [Category.{vC} C] [Preadditive C]
    (F D : SmoothRep.{0,uG,uV} ℂ G ⥤ C) [F.Additive] [D.Additive]
    (X : SmoothRep.{0,uG,uV} ℂ G)
    (a : ∀ j, Retract (F.obj (blockObject hP j X)) (D.obj (blockObject hP j X))) :
    Retract (F.obj X) (D.obj X) where
  i := fromBlockMaps hP F D (fun j => (a j).i)
  r := fromBlockMaps hP D F (fun j => (a j).r)
  retract := by
    apply map_blockIn_ext hP F
    intro j
    rw [in_fromBlockMaps_assoc, in_fromBlockMaps, ← Category.assoc, (a j).retract,
      Category.id_comp, Category.comp_id]

end Langlands.SmoothRep

universe u v
open AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  (hi : IsMaximalSplitTorus i)
  (hν : haveI := hG.isAffineHom; IsGenericCocharacter i ν)

local notation "roots" => relativeRootSystem k G hG T i hi

variable [LinearOrder (aubertRoots hG i ν)]

/-- Every single degree is a retract of the Aubert image, also for objects of
infinite length. -/
def rationalDLCohomologyRetract (q : ℕ) (X : aubertReps.{u,v} hG) :
    Retract ((rationalDLCohomology hG i ν hi hν q).obj X)
      ((rationalAubertFunctor hG i ν hi hν).obj X) := by
  let := hG.isAffineHom
  let := hi.isSplitSubtorus.mono
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  let := simpleRelativeRootFintype i roots hi.isSplitSubtorus.1 ν
  let hp := rationalAubertDecomposition.{u,v} hG i ν hi hν
  refine SmoothRep.fromBlockRetracts hp (rationalDLCohomology hG i ν hi hν q)
    (rationalAubertFunctor hG i ν hi hν) X ?_
  intro j
  have hm := SmoothRep.blockObject_mem hp j X
  by_cases hq : q = rationalAubertDegree hG i ν hi j.out
  · subst q
    let e := (rationalDLCohomologyIsoAubert hG i ν hi hν j.out).app ⟨_, hm⟩
    exact ⟨e.hom, e.inv, e.hom_inv_id⟩
  · exact ⟨0, 0, (rationalDLCohomology_isZero hG i ν hi hν j.out _ hm q hq).eq_of_src _ _⟩

/-- Cohomology in each degree preserves finite length. -/
theorem rationalDLCohomology_finiteLength (q : ℕ) :
    haveI := hG.isAffineHom
    letI : TopologicalSpace (RationalPoint k G.X) := pointTopology
    SmoothRep.PreservesFiniteLength (rationalDLCohomology.{u,v} hG i ν hi hν q) := by
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  intro X hX
  exact (SmoothRep.finiteLengthProperty.{u,max (u+1) v} (RationalPoint k G.X)).prop_of_retract
    (rationalDLCohomologyRetract hG i ν hi hν q X)
    (rationalAubertFunctor_preservesFiniteLength hG i ν hi hν X hX)

end Langlands.Aubert.General.RationalPointFamily
