import Langlands.Ngo.Hitchin.PicardKernel
import Langlands.Ngo.Hitchin.Cameral

/-! # Thinness of the stack kernel on a geometric curve -/

noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- On the base change `X_Ω` of a smooth curve to an algebraically closed field,
let `j : J ⟶ H` be a map of commutative group schemes with `J` smooth and affine,
which is an isomorphism over an open `V` whose complement consists of the
geometric points indexed by a finite set `S`. Then every groupoid fibre of the
stack kernel of `j` over a test scheme over `Ω` has at most one arrow between any
two objects. -/
def PicardKernelThinStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom]
    (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of k))
    {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H),
    IsAffineHom J.toGrp.X.hom → Smooth J.toGrp.X.hom →
    ∀ (V : (family X (Over.mk t)).left.Opens), IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    ∀ (S : Finset (Over.mk t ⟶ X)), (∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) →
    ∀ (T : Over (Spec (.of Ω)))
      (R R' : picardKernelFiber (Over.mk (projection X (Over.mk t))) j T),
      Subsingleton (R ⟶ R')

end Langlands.Ngo.Hitchin
