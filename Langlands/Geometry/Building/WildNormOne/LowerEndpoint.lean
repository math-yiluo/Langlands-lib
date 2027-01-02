import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.TorusFiltration.Points

/-! # The lower endpoint via induced-torus images -/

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

/-- At depth `1/4` the point already belongs to the subgroup generated
by the images of the standard subgroups of induced tori. -/
def LowerEndpointStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 2] (t : Fˣ) (ζ : F),
    localFieldOrder F t = 1 → ζ ^ 2 + ζ + 1 = 0 →
    let K := ↥(inertiaFixedField F)
    let a := Units.map (algebraMap F K).toMonoidHom t
    ∀ (D : Type) [Field D] [Algebra K D] [FiniteDimensional K D] [IsGalois K D]
      (v : D), IsQuartic K D a v →
    ∀ x : rationalPoints (torus K D).toGrp,
      (coord K D x : D) = 1 + algebraMap K D (a : K) * v →
      x ∈ inducedTorusStandardImages F (torus K D) (1 / 4)

end Langlands.Geometry.Building.WildNormOne
