import Langlands.GroupScheme.FiniteFieldTorsorPoint.CommutativeLang
import Langlands.GroupScheme.FiniteTypeIdentityComponent
import Langlands.GaloisCohomology.FiniteField.TwistEvaluation

/-! # Neutral geometric points and the fixed kernel over a finite field -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

universe u

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
  [LocallyOfFiniteType G.X.hom]

/-- Geometric points of the commutative group. -/
abbrev geometricPoints :=
  affinePoints G.toGrp (CommAlgCat.of k (AlgebraicClosure k))

/-- The map on geometric points of the inclusion of the neutral component. -/
noncomputable def neutralInclusion :
    affinePoints (finiteTypeIdentityComponent G.toGrp) (CommAlgCat.of k (AlgebraicClosure k)) →*
      geometricPoints k G :=
  affinePointsTarget _ (finiteTypeIdentityComponentι G.toGrp)
    (CommAlgCat.of k (AlgebraicClosure k))

/-- Geometric points modulo the geometric points of the neutral component. -/
abbrev componentGroup := geometricPoints k G ⧸ (neutralInclusion k G).range

/-- Projection onto the quotient by the neutral subgroup. -/
noncomputable def componentProjection : geometricPoints k G →* componentGroup k G :=
  QuotientGroup.mk' (neutralInclusion k G).range

/-- The neutral group has finite type. Its geometric points form a torsion
kernel on which the Lang map is onto, and its rational points identify with
the Frobenius-fixed elements of the kernel. -/
def NeutralPointStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom],
    let H := finiteTypeIdentityComponent G.toGrp
    let c := componentProjection k G
    let σ := geometricFrobeniusOnPoints k G.toGrp
    QuasiCompact H.X.hom ∧
    IsSmoothRep (ProfiniteCohomology.twistModule k (geometricPoints k G)) ∧
    (∀ x, c x = 1 → IsOfFinOrder x) ∧
    (∀ x, c x = 1 → ∃ h, c h = 1 ∧ h * (σ h)⁻¹ = x) ∧
    Finite (affinePoints H (CommAlgCat.of k k)) ∧
    ∃ e : affinePoints H (CommAlgCat.of k k) ≃ {x : geometricPoints k G // c x = 1 ∧ σ x = x},
      ∀ y, (e y).val = neutralInclusion k G (extend k (AlgebraicClosure k) H y)

end Langlands.GroupScheme.GaloisPoint
