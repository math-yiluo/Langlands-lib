import Langlands.Endoscopy.Classification.OrderedOrbitLift
import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates

/-! # Comparison of an actual cut with a rational twisted Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
namespace Langlands.Endoscopy.Classification.LocalGroup.Cut
open GroupScheme SimultaneousTransfer _root_.Topology
open scoped PointInstances
universe u g

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {α : G ≅ G} {β : M ≅ M} {L : LocalGroup.{g}} {H : OpenSubgroup L.X}

/-- Coordinates on the identity component, with the source coset representative
on the right. The inclusion of the Levi and the radical are in the actual cut. -/
structure RationalChart (C : Cut L H) (D : LeviCoordinates α β) where
  j : rationalPoints G →* L.X
  embedding : IsEmbedding j
  image : j.range = L.identity.toSubgroup
  rep : L.X
  twist : ∀ g, j (rationalPoints.mapEquiv α g) = rep * j g * rep⁻¹
  levi : ∀ m, ∃ v : C.M, v.val.val = j (D.chart.i m)
  radical : D.chart.U.map j = C.chart.U.map H.toSubgroup.subtype

/-- The Levi term and rational coordinate may differ by a change of representative. -/
def RationalChart.Represents {C : Cut L H} {D : LeviCoordinates α β} (R : C.RationalChart D)
    (x : C.M) (y : rationalPoints M) : Prop :=
  ∃ v : C.M, ConjugateIn C.leviGroup x v ∧ v.val.val = R.j (D.chart.j y) * R.rep

/-- Transport the full centralizer test, half modulus, Jacobian and moving
discriminant quotient to the cut. The last assertion applies in a contracting chamber. -/
def RationalCutStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {α : G ≅ G} {β : M ≅ M} {L : LocalGroup.{g}} {H : OpenSubgroup L.X}
    {C : Cut L H} {D : LeviCoordinates α β} (R : C.RationalChart D)
    (x : C.M) (p : D.regular), R.Represents x p.val.val →
    C.CentralizerTest x ∧ C.chart.root x = D.chart.root p.val.val ∧
    C.chart.Jacobian x (D.jac p.val.val) ∧
    sqrtDiscriminant α (D.chart.j p.val.val) = sqrtDiscriminant β p.val.val *
      (C.chart.root x : ℂ) * D.jac p.val.val ∧
    (C.chart.Jacobian x (C.chart.root x ^ 2)⁻¹ →
      sqrtDiscriminant α (D.chart.j p.val.val) * (C.chart.root x : ℂ) = sqrtDiscriminant β p.val.val)

end Langlands.Endoscopy.Classification.LocalGroup.Cut
