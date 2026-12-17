import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPoints
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Smooth reduction and the component quotient on geometric points -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

universe u

/-- A smooth closed subgroup over a perfect field realizes both the geometric
points and their quotient by the neutral component. -/
def SmoothReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom],
    ∃ (H : CommGroupScheme (Spec (.of k))) (j : H.toGrp ⟶ G.toGrp)
      (h : LocallyOfFiniteType H.X.hom),
      letI := h
      let f := affinePointsTarget H.toGrp j (CommAlgCat.of k (AlgebraicClosure k))
      Smooth H.X.hom ∧ IsClosedImmersion j.hom.hom.left ∧
      Set.range j.hom.hom.left = Set.univ ∧
      (QuasiCompact G.X.hom → QuasiCompact H.X.hom) ∧
      Function.Bijective f ∧
      ∃ e : componentGroup k H ≃* componentGroup k G,
        ∀ p : geometricPoints k H, e (componentProjection k H p) = componentProjection k G (f p)

end Langlands.GroupScheme.GaloisPoint
