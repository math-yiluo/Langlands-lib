import Langlands.Representation.CuspidalInduction.ParahoricReduction
import Langlands.Representation.CuspidalInduction.ReducedChart
import Langlands.Representation.CuspidalInduction.FieldTheorems
import Langlands.Representation.CuspidalInduction.Definition24

/-! One pair of actual subgroup families for both theorems, the
absolute-root formulas after unramified comparison, and the residue maps.
Neither pro-order nor a choice of compatible reduction maps is an input. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.KP
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.Covering.KaplanSzpruch Langlands.BruhatTits.SpecialCompact Actual
attribute [local instance] affineSource pointTopology OrdinaryDepth.extendedAffine
universe k u v w z
variable {κ : Type k} [Field κ] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : KPBuildingDatum G} (d : D.SatisfiesGroupAxioms)
    (pr : PrasadRationalStatement.{u})
    (L : Filtration D.base)
    (fil : L.Z.SatisfiesFiltrationAxioms) (double : L.Z.IsDoubleRootCommutatorFriendly)
    (op : L.Z.IsOpenFiltration)
    (models : PointModels D.base L.J L.K)
    (joint : JointSpecialCompactBasisExistenceStatement.{u})
    (ks0 : LocalSplittingsStatement.{u,u}) (ks : LocalSplittingsStatement.{u,v})

include models joint ks0 ks in
theorem application
    (ex : ∃ t : D.base.UnramifiedComparisonTorus, Nonempty t.ApartmentLift)
    (desc : ∀ (t : D.base.UnramifiedComparisonTorus) (B : t.ApartmentLift) x r,
      (B.buildingData.moyPrasad B.centralizer_isTorus (B.e x) r).comap
        (rationalExtend F (UnramifiedClosure F) G) = L.Z.moyPrasad x r)
    (hp : ((ringChar 𝓀[F] : ℕ) : κ) ≠ 0) :
    OrdinaryDepth.Definition24 D.base L.J L.K ∧
    FieldTheorems.{k,u,v,w,z} κ D.base L.J L.K ∧
    ∀ x, ∃ (M : GroupScheme (Spec (CommRingCat.of 𝓀[F])))
      (red : L.J x 0 →* rationalPoints M),
      ReductiveReduction (reducedChart d pr L fil double op) red := by
  let h := reducedChart d pr L fil double op
  exact ⟨OrdinaryDepth.definition24 L ex desc,
    field_theorems h (pro_of_models h models) joint ks0 ks hp,
    reductions h d pr models⟩

end CuspidalInduction.RootMotion.KP
