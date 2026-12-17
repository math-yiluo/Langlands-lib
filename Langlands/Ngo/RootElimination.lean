import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.PartialPrincipalTorus

/-! # Removing the simple root vectors outside a toral centralizer -/

universe u

open AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

/-- A toral vector with a standard vanishing subsystem plus the pinned sum
is conjugate to its sum with just the commuting simple root vectors. -/
def RootEliminationStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (ξ : lieKernel p.torus.toGrp k)
    (l : characterLattice p.torus →+ ℚ),
    (∀ i ∈ p.base.support, 0 ≤ l (p.rootDatum.root i)) →
    (∀ i, (Lie.characterValue (p.rootDatum.root i) ξ.val : DualNumber k).snd = 0 ↔
      l (p.rootDatum.root i) = 0) →
    ∃ (g : Lie.AffinePoints G k) (S : Finset p.base.support),
      (∀ i : p.base.support, i ∈ S ↔ l (p.rootDatum.root i) = 0) ∧
      toralVector p ξ ∈ principalGrade p 0 ∧
      ⁅toralVector p ξ, partialPrincipalPlus p S⁆ = 0 ∧
      adjoint G k g (toralVector p ξ + principalPlus p) =
        toralVector p ξ + partialPrincipalPlus p S

end Langlands.Ngo

#check Langlands.Ngo.RootEliminationStatement
#print Langlands.Ngo.RootEliminationStatement
#print axioms Langlands.Ngo.RootEliminationStatement
