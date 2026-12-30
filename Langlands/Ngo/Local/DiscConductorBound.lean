import Langlands.Ngo.Local.DiscArc
import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.LieRegular
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralDilation

/-! # Discriminant excess at nonregular reduction -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie

namespace Langlands.Ngo.Local

/-- A failure of regularity on the geometric disc forces the discriminant
order to exceed the cameral conductor by at least two. -/
def DiscConductorBoundStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (vectorScheme G)}
    {χ : vectorScheme G ⟶ toralBase k p.rootDatum},
    GoodCharacteristic k p.base → RepresentsAdjoint G b → IsCharacteristicMap p χ →
    ∀ (Y : Additive (lieKernel G (PowerSeries K)))
      (a : toralInvariants k p.rootDatum →ₐ[k] PowerSeries K),
      vectorPoints G (PowerSeries K) Y ≫ χ = toralBasePoints k p.rootDatum _ a →
      a (rootDiscriminant k p.rootDatum) ≠ 0 →
      ¬ Set.range (vectorPoints G (PowerSeries K) Y).left ⊆ lieRegular p b →
      ∀ (x : toralAlgebra K (characterLattice p.torus) →ₐ[K] GeometricClosure K)
        (hx : HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x),
        IsCameralLift (extendArc a) x →
        cameralConductor p.rootDatum x hx + 2 ≤ discriminantOrder (extendArc a)

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.DiscConductorBoundStatement
