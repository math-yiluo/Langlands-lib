import Langlands.Stabilization.Geometric.Descent.DescendantLevels
import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.GaloisPointDescent

/-! # Integrality of the generalized Weyl polynomial at one place -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

open GroupScheme GroupScheme.GaloisPointComparison

/-- Let `q : G → Q` be a quotient by a central induced torus over `k`, and let `L` be a
nonarchimedean local field over `k`. If the image in `Q(L)` of a rational section `x` of `Q` is
conjugate, by the image of some `g ∈ G(L)`, into the image of the integral points of a reductive
model of `G_L`, then every coefficient of the generalized Weyl polynomial of `x` is integral
in `L`. -/
def LocalWeylIntegralityStatement : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (L : Type u) [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [Algebra k L]
    (Z : CommGroupScheme (Spec (CommRingCat.of k))) (G Q : GroupScheme (Spec (CommRingCat.of k)))
    (i : Z.toGrp ⟶ G) (q : G ⟶ Q) (h : CentralQuotient i q)
    (M : LocalFieldIntegralModel L (baseChanged k L G)), IsReductive M.group →
    ∀ (x : rationalPoints Q) (g : G.affinePoints (CommAlgCat.of k L)),
      G.affinePointsTarget q (CommAlgCat.of k L) g *
          GaloisPoint.extend k L Q (rationalCoeffEquiv k Q x) *
          (G.affinePointsTarget q (CommAlgCat.of k L) g)⁻¹ ∈
        (M.coefficientIntegralPoints k L).map (G.affinePointsTarget q (CommAlgCat.of k L)) →
      ∀ n : ℕ, algebraMap k L ((weylPolynomial h.target x).coeff n) ∈ 𝒪[L]

end Langlands.Stabilization.Geometric.Descent
