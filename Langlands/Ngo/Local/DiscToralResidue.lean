import Langlands.Ngo.Local.DiscToralProjection
import Langlands.Ngo.ChevalleyRestriction
import Langlands.Ngo.ToralDilation

/-! # Constancy of the toral part for reductions with fixed characteristic map value -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie

namespace Langlands.Ngo.Local

/-- A Borel Lie vector over an extension whose characteristic is defined
on the algebraically closed field of constants has toral part defined there. -/
def DiscToralResidueStatement : Prop :=
  ∀ {k K L : Type u} [Field k] [Field K] [IsAlgClosed K] [Field L]
    [Algebra k K] [Algebra k L] (i : K →ₐ[k] L)
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (χ : vectorScheme G ⟶ toralBase k p.rootDatum),
    IsCharacteristicMap p χ →
    ∀ (Y : Additive (lieKernel G L)) (a : toralInvariants k p.rootDatum →ₐ[k] K),
      Y ∈ (Dynamic.parabolic p.positiveGm).lie L →
      vectorPoints G L Y ≫ χ = toralBasePoints k p.rootDatum L (i.comp a) →
      ∃ ξ : lieKernel p.torus.toGrp K,
        Y - lieKernelMapLinear G i (toralVector p ξ) ∈ (Dynamic.unipotent p.positiveGm).lie L

end Langlands.Ngo.Local
