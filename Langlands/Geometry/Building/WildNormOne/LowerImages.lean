import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.TorusFiltration.Points

/-! # The lower bound on induced-torus images -/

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

/-- Above depth `1/4` the image subgroup generated using all induced tori
is congruent to one modulo the lower uniformizer in the quartic field. -/
def LowerImagesStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 2] (t : Fˣ) (ζ : F),
    localFieldOrder F t = 1 → ζ ^ 2 + ζ + 1 = 0 →
    let K := ↥(inertiaFixedField F)
    let a := Units.map (algebraMap F K).toMonoidHom t
    ∀ (D : Type) [Field D] [Algebra K D] [FiniteDimensional K D] [IsGalois K D]
      (v : D), IsQuartic K D a v →
    ∀ r : ℝ≥0, 1 / 4 < r →
    letI : Algebra (fixedFieldIntegers F) D :=
      Algebra.compHom D (algebraMap (fixedFieldIntegers F) K)
    ∀ y ∈ inducedTorusStandardImages F (torus K D) r,
      IsIntegral (fixedFieldIntegers F) (((coord K D y : D) - 1) / algebraMap K D (a : K))

end Langlands.Geometry.Building.WildNormOne
