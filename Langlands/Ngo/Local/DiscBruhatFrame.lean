import Langlands.Ngo.PrincipalBorel

/-! # Constant Weyl representatives for residue flags -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

/-- Bruhat decomposition over an extension field with the middle representative
defined over the field of the pinning. -/
def DiscBruhatFrameStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (g : AffinePoints G K),
    ∃ (x y : AffinePoints G K) (n : normalizerPoints p.inclusion),
      x ∈ (Dynamic.parabolic p.positiveGm).carrier _ ∧
      y ∈ (Dynamic.parabolic p.positiveGm).carrier _ ∧
      g = x * (G.constantPoint n.val _ * y)

end Langlands.Ngo.Local
