import Langlands.Ngo.Local.SpringerLattice

/-! # Lifting the free component quotient of the local Picard group -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- A single lattice in the local Picard group lifts the component quotient
by torsion for every ind-scheme presentation. -/
def PicardComponentLiftStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {p : SplitPinning G} {b : SchemeAction G (Lie.vectorScheme G)}
    {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
    {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}
    (c : SpringerComparison p b χ ε), GoodCharacteristic k p.base →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∃ (Λ : Type u) (_ : CommGroup Λ) (_ : Group.FG Λ) (_ : IsMulTorsionFree Λ)
      (l : Λ →* (c.picard a).obj (CommAlgCat.of K K)),
      ∀ P : IndSchemePresentation (c.picard a ⋙ forget CommGrpCat),
        c.IsComponentLift a l P

end Langlands.Ngo.Local
