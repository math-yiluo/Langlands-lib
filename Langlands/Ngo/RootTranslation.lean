import Langlands.Ngo.ToralCentralizer

/-! # Translation along a root line in the adjoint action -/

universe u

open AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo

/-- For a root with nonzero differential on a toral vector one can add
an arbitrary root vector by conjugation. The same conjugation changes each
weight vector only in weights shifted by positive multiples of the root. -/
def RootTranslationStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (ξ : lieKernel p.torus.toGrp k)
    (α : characterLattice p.torus), α ∈ roots p.inclusion →
    (Lie.characterValue α ξ.val : DualNumber k).snd ≠ 0 →
    ∀ w ∈ weightSpace p.inclusion α, ∃ g : Lie.AffinePoints G k,
      adjoint G k g (toralVector p ξ) = w + toralVector p ξ ∧
      ∀ (β : characterLattice p.torus) (v : Additive (lieKernel G k)),
        v ∈ weightSpace p.inclusion β →
        adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α)

end Langlands.Ngo

#check Langlands.Ngo.RootTranslationStatement
#print Langlands.Ngo.RootTranslationStatement
#print axioms Langlands.Ngo.RootTranslationStatement
