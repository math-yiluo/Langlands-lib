import Langlands.Ngo.ToralCentralizer
import Langlands.Ngo.PrincipalBorel

/-! # Descent of toral components of Borel tangent vectors -/

universe u
open AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo.Local

/-- Toral components modulo the positive unipotent Lie algebra are unique
and descend through injective extensions of coefficient algebras. -/
def DiscToralProjectionStatement : Prop :=
  ∀ {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {A : Type u} [CommRing A] [Algebra k A]
    (y : Additive (lieKernel G A)),
    let U := Dynamic.unipotent p.positiveGm
    (y ∈ (Dynamic.parabolic p.positiveGm).lie A ↔
      ∃! z : lieKernel p.torus.toGrp A, y - toralVector p z ∈ U.lie A) ∧
    ∀ {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B),
      Function.Injective f → ∀ ξ : lieKernel p.torus.toGrp B,
      lieKernelMapLinear G f y - toralVector p ξ ∈ U.lie B →
      ∃ z : lieKernel p.torus.toGrp A, y - toralVector p z ∈ U.lie A ∧
        lieKernelMap p.torus.toGrp f z = ξ

end Langlands.Ngo.Local
