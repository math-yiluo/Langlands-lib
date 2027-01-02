import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.TorusFiltration.Points

/-! # First congruence in the lower norm-one model -/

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

/-- The first congruence of the connected model maps into field units
congruent to one modulo the lower uniformizer. -/
def LowerModelStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharP F 2] (t : Fˣ) (ζ : F),
    localFieldOrder F t = 1 → ζ ^ 2 + ζ + 1 = 0 →
    let K := ↥(inertiaFixedField F)
    let a := Units.map (algebraMap F K).toMonoidHom t
    ∀ (D : Type) [Field D] [Algebra K D] [FiniteDimensional K D] [IsGalois K D]
      (v : D), IsQuartic K D a v →
    ∀ [IsAffine (torus K D).X.left] (hT : IsTorus (torus K D).toGrp),
    letI : Algebra (fixedFieldIntegers F) D :=
      Algebra.compHom D (algebraMap (fixedFieldIntegers F) K)
    ∀ y ∈ (connectedNeronModel F (torus K D) hT).congruenceSubgroup,
      IsIntegral (fixedFieldIntegers F) (((coord K D y : D) - 1) / algebraMap K D (a : K))

end Langlands.Geometry.Building.WildNormOne
