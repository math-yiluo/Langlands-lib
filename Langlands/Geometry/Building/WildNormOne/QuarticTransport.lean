import Langlands.Geometry.Building.WildNormOne.QuarticPoint
import Langlands.Geometry.Building.TorusFiltration.Points

/-! # Scalar extension of the quartic and its norm-one point -/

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

/-- Scalar extension to an inertia fixed field where the parameter maps
to a uniformizer or its cube. The chosen identification of norm-one groups
respects the field embedding on every rational coordinate. -/
def QuarticTransportStatement : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (t : Fˣ) (ζ : F), ζ ^ 2 + ζ + 1 = 0 →
    ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
      (v : E), IsQuartic F E t v →
    ∀ (B : Type) [Field B] [ValuativeRel B] [TopologicalSpace B]
      [IsNonarchimedeanLocalField B] [CharP B 2] (s : Bˣ), localFieldOrder B s = 1 →
    let K := ↥(inertiaFixedField B)
    ∀ [Algebra F K] (d : ℕ), d = 1 ∨ d = 3 →
      let a := Units.map (algebraMap B K).toMonoidHom (s ^ d)
      algebraMap F K (t : F) = (a : K) →
      ∃ (D : Type) (_ : Field D) (_ : Algebra K D) (_ : FiniteDimensional K D)
        (_ : IsGalois K D) (j : E →+* D)
        (e : baseChanged F K (torus F E).toGrp ≅ (torus K D).toGrp),
        (∀ b : F, j (algebraMap F E b) = algebraMap K D (algebraMap F K b)) ∧
        IsQuartic K D a (j v) ∧
        ∀ x : rationalPoints (torus F E).toGrp,
          (coord K D (rationalPoints.map e.hom (rationalExtend F K (torus F E).toGrp x)) : D) =
            j (coord F E x)

end Langlands.Geometry.Building.WildNormOne
