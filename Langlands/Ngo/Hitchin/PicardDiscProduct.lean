import Langlands.Ngo.Hitchin.CameralPicardDefect

/-! # The stack kernel as the product of the local kernels -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme

namespace Langlands.Ngo.Hitchin

/-- The geometric curve `X_Ω` as a scheme over `Spec Ω`. -/
abbrev geometricCurve {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k))) (t : Spec (.of Ω) ⟶ Spec (.of k)) :
    Over (Spec (.of Ω)) :=
  Over.mk (projection X (Over.mk t))

/-- Ngô, §4.9.1: for a smooth separated curve `X` over a field `k`, a geometric
point `t : Spec Ω ⟶ Spec k` with `Ω` algebraically closed, and a map `j : J ⟶ H` of
smooth affine commutative group schemes over `X_Ω` which is an isomorphism off a
finite set of `Ω`-points, the stack kernel of `Bun_J ⟶ Bun_H` is represented by the
product of the local kernels on the completed discs at these points. -/
def PicardDiscProductStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of k)) {J H : CommGroupScheme (family X (Over.mk t)).left}
    (j : J ⟶ H), HasPicardDiscProduct X t j

/-- Ngô, §4.9.1, dimension count: in the setting of `PicardDiscProductStatement`,
if the local kernels at the points off `V` have dimensions `n x`, then the stack
kernel is represented by a smooth group scheme isomorphic to their product, and the
global defect is `∑ₓ n x`. -/
def PicardDiscDefectStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom]
    [IsSeparated X.hom] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (t : Spec (.of Ω) ⟶ Spec (.of k)) {J H : CommGroupScheme (family X (Over.mk t)).left}
    (j : J ⟶ H), IsAffineHom J.toGrp.X.hom → IsAffineHom H.toGrp.X.hom →
    Smooth J.toGrp.X.hom → Smooth H.toGrp.X.hom →
    ∀ (V : (family X (Over.mk t)).left.Opens), IsIso ((CommGroupScheme.baseChange V.ι).map j) →
    ∀ (S : Finset (Over.mk t ⟶ X)), (∀ x, x ∈ S ↔ mark X x (IsLocalRing.closedPoint Ω) ∉ V) →
    ∀ (Q : S → GroupScheme (Spec (.of Ω))) (n : S → ℕ),
      (∀ x : S, ∃ d : FormalDisc X t, d.point = x.val.left ∧
        IsPicardDiscKernel ((CommGroupScheme.baseChange d.map).map j) (Q x)) →
      (∀ x, topologicalKrullDim (Q x).X.left = (n x : WithBot ℕ∞)) →
      HasGlobalDefect (geometricCurve X t) j (∑ x, n x) ∧
        ∃ R : PicardKernelRepresentation (geometricCurve X t) j,
          Smooth R.group.X.hom ∧ Nonempty (R.group.toGrp ≅ GroupScheme.pi Q)

end Langlands.Ngo.Hitchin
