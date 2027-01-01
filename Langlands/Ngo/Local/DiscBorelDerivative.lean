import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.PrincipalBorel

/-! # Toral integrality for logarithmic derivatives in a Borel frame -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

/-- If scalar logarithmic derivatives belong to the coefficient subring,
then the difference of the left logarithmic derivatives of `b * u` and `u`,
transported by `u`, is a Borel vector with integral toral component. -/
def DiscBorelDerivativeStatement : Prop :=
  ∀ {k D E : Type u} [Field k] [CommRing D] [Field E] [Algebra k D] [Algebra k E]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (e : D →ₐ[k] E), Function.Injective e →
    ∀ (d : E →ₐ[k] DualNumber E), (∀ a, (d a).fst = a) →
      (∀ a : Eˣ, ∃ c : D, (d (a : E)).snd = (a : E) * e c) →
      ∀ (b u : AffinePoints G E), b ∈ (Dynamic.parabolic p.positiveGm).carrier _ →
        ∀ (v w : Additive (lieKernel G E)),
          affineMap G d (b * u) = Lie.constant G (b * u) * v.toMul.val →
          affineMap G d u = Lie.constant G u * w.toMul.val →
          let y := adjoint G E u (v - w)
          y ∈ (Dynamic.parabolic p.positiveGm).lie E ∧
          ∃ z : lieKernel p.torus.toGrp D,
            y - toralVector p (lieKernelMap p.torus.toGrp e z) ∈
              (Dynamic.unipotent p.positiveGm).lie E

end Langlands.Ngo.Local
