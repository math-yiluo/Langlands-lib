import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates
import Langlands.GroupScheme.SubgroupFunctorProduct
import Langlands.GroupScheme.Dynamic.LeviParabolicDefinitions

/-! # A defining cocharacter for a composite twisted parabolic -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u

/-- The successive embedding is the centralizer of a cocharacter fixed by every
nested twisted point. Its parabolic and radical are exact products on each test. -/
def NestedTwistedCocharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [TopologicalSpace F]
    {G M N : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffine M.X.left] [IsAffine N.X.left]
    {α : G ≅ G} {β : M ≅ M} {γ' : N ≅ N} (L : LeviCoordinates α β) (Q : LeviCoordinates β γ'),
    ∃ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G,
      (∀ n : rationalPoints N, ψ ≫ (adjointAt α (L.chart.j (Q.chart.j n))).hom = ψ) ∧
      (Dynamic.centralizer ψ).IsRepresentedBy ((Q.levi ≫ Q.incl) ≫ L.levi ≫ L.incl) ∧
      (Dynamic.parabolic ψ).IsPointwiseProduct
        (SubgroupFunctor.range (Q.incl ≫ L.levi ≫ L.incl))
        (SubgroupFunctor.range (L.radical ≫ L.incl)) ∧
      (Dynamic.unipotent ψ).IsPointwiseProduct
        (SubgroupFunctor.range ((Q.radical ≫ Q.incl) ≫ L.levi ≫ L.incl))
        (SubgroupFunctor.range (L.radical ≫ L.incl))

#check NestedTwistedCocharacterStatement

end Langlands.Stabilization.Local.WeightedPadic
