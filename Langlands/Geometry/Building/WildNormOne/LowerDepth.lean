import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.TorusFiltration.Points

/-! # Exact depth over the lower unramified field -/

noncomputable section

open AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.WildNormOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- The exact minimal congruent depth of the quartic norm-one point
when the Artin–Schreier parameter is the reciprocal of a uniformizer. -/
def LowerDepthStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 2] (t : Fˣ) (ζ : F),
    localFieldOrder F t = 1 → ζ ^ 2 + ζ + 1 = 0 →
    let K := ↥(inertiaFixedField F)
    let a := Units.map (algebraMap F K).toMonoidHom t
    ∀ (D : Type) [Field D] [Algebra K D] [FiniteDimensional K D] [IsGalois K D]
      (v : D), IsQuartic K D a v →
    ∀ [IsAffine (torus K D).X.left] (hT : IsTorus (torus K D).toGrp)
      (x : rationalPoints (torus K D).toGrp),
      (coord K D x : D) = 1 + algebraMap K D (a : K) * v →
      ∀ r : ℝ≥0, x ∈ minimalCongruentPoints F (torus K D) hT r ↔ r ≤ 1 / 4

end Langlands.Geometry.Building.WildNormOne
