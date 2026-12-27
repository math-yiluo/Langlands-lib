import Langlands.Ngo.PrincipalBorel
import Langlands.Ngo.ToralCentralizer

/-! # Fixed flags from a missing simple root -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

/-- If a simple coordinate and the corresponding differential on the toral
part both vanish in some Borel, there are fixed flags outside any finite
list of Borel cosets. -/
def SimpleRootFlagStatement : Prop :=
  ∀ {k : Type u} [Field k] [Infinite k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (a : p.base.support) (ξ : lieKernel p.torus.toGrp k),
    (Lie.characterValue (-p.rootDatum.root a) ξ.val : DualNumber k).snd = 0 →
    ∀ (n : Additive (lieKernel G k)),
      n ∈ (⨆ i : {i : p.rootIndex // p.base.IsPos i ∧ i ≠ a.val},
        weightSpace p.inclusion (p.rootDatum.root i.val)) →
    ∀ (X : Additive (lieKernel G k)) (v : Lie.AffinePoints G k),
      adjoint G k v X = toralVector p ξ + n →
    ∀ F : Set (Lie.AffinePoints G k), F.Finite →
      ∃ g : Lie.AffinePoints G k, adjoint G k g⁻¹ X ∈ principalBorelLie p ∧
        ∀ t ∈ F, ¬ ∃ c : Lie.AffinePoints (principalBorel p) k,
          t⁻¹ * g = c ≫ (principalBorelHom p).hom.hom

end Langlands.Ngo.Local
