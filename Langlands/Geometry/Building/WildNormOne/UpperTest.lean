import Langlands.Geometry.Building.WildNormOne.SmoothCongruence
import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.TorusFiltration.Points

/-! # A smooth test for the cubic upper field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building.WildNormOne

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- The upper norm-one point admits a smooth test with both sections
reducing to the same point. -/
def UpperTestStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 2] (s : Fˣ) (ζ : F),
    localFieldOrder F s = 1 → ζ ^ 2 + ζ + 1 = 0 →
    let K := ↥(inertiaFixedField F)
    let a := Units.map (algebraMap F K).toMonoidHom (s ^ 3)
    ∀ (D : Type) [Field D] [Algebra K D] [FiniteDimensional K D] [IsGalois K D]
      (v : D), IsQuartic K D a v →
    ∀ x : rationalPoints (torus K D).toGrp,
      (coord K D x : D) = 1 + algebraMap K D (a : K) * v →
      HasSmoothTest F (torus K D).toGrp x

end Langlands.Geometry.Building.WildNormOne
