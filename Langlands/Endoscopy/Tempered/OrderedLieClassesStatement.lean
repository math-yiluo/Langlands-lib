import Langlands.Endoscopy.Tempered.FactorDilationStatement
import Langlands.Endoscopy.LieTrace.OrdinaryDualGroups

/-! # Stable Lie classes of an ordered ordinary row -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace LieTrace.OrdinaryContext LieKernel KernelRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 10000 in
/-- An ordinary diagram over a pinned row identifies the ambient image fiber.
The ambient and both factor transversals consist of regular elements. -/
def OrderedLieClassesStatement : Prop :=
  ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {C : OrdinaryContext K G G H} {D : OrdinaryData G H},
    OrdinaryGeometry C D → C.HasPinnedDualGroups → (∀ g, C.twist g = g) →
    IsConnectedReductive L → IsConnectedReductive R →
    ∀ (p : H ⟶ L) (q : H ⟶ R) (e : Space H ≃L[F] (Space L × Space R)),
    (∀ z, e z = (Lie.targetMapLinear p F z, Lie.targetMapLinear q F z)) →
    ∀ (i : FactorIndex K D e) {x : Space G}, C.Diagram i.1.y x →
    (∀ z ∈ stable H K i.1.y, z ∈ D.rows ∧ {u | D.image z u} = stable G K x) ∧
    LieOrbitRepresentatives (rationalPoints G) (stable G K x) i.1.X.point ∧
    (∀ u ∈ stable G K x, Regular G u) ∧
    LieOrbitRepresentatives (rationalPoints L) (stable L K (e i.1.y).1) i.2.1.point ∧
    (∀ v ∈ stable L K (e i.1.y).1, Regular L v) ∧
    LieOrbitRepresentatives (rationalPoints R) (stable R K (e i.1.y).2) i.2.2.point ∧
    (∀ w ∈ stable R K (e i.1.y).2, Regular R w)

end Langlands.Endoscopy.Tempered
