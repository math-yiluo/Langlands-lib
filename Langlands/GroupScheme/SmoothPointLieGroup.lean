import Langlands.AlgebraicGeometry.PointManifold.SmoothSchemeProducts
import Langlands.GroupScheme.Rational.Characters
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! # Rational points of smooth group schemes over complete fields form analytic Lie groups -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open _root_.AlgebraicGeometry
open scoped Manifold ContDiff CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry.PointManifold Langlands.AlgebraicGeometry.PointTopology

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] {n : ℕ}

attribute [local instance] rationalSchemeTopology

/-- With the canonical analytic atlas on its identity-test points, a group scheme over a
complete field that is smooth of relative dimension `n` has an analytic Lie group of points. -/
theorem smoothPointLieGroup (G : GroupScheme (Spec (CommRingCat.of K)))
    (hG : SmoothOfRelativeDimension n G.X.hom) :
    letI := smoothSchemePointCharts hG
    LieGroup 𝓘(K, Fin n → K) ω (rationalPoints G) := by
  letI := smoothSchemePointCharts hG
  letI := smoothSchemePointCharts (smoothOfRelativeDimension_tensor hG hG)
  haveI : IsManifold 𝓘(K, Fin n → K) ω (RationalPoint K G.X) := smoothSchemePointIsManifold hG
  refine { toIsManifold := inferInstance, contMDiff_mul := ?_, contMDiff_inv := ?_ }
  · exact (contMDiff_rationalSchemePointsMap (smoothOfRelativeDimension_tensor hG hG) hG
      (MonObj.mul (X := G.X))).comp (contMDiff_rationalPointPair hG hG)
  · exact contMDiff_rationalSchemePointsMap hG hG (GrpObj.inv (X := G.X))

/-- Group-scheme homomorphisms are analytic on rational points. -/
theorem contMDiff_rationalPointsMap {G H : GroupScheme (Spec (CommRingCat.of K))} {m : ℕ}
    (hG : SmoothOfRelativeDimension n G.X.hom) (hH : SmoothOfRelativeDimension m H.X.hom)
    (f : G ⟶ H) :
    letI := smoothSchemePointCharts hG
    letI := smoothSchemePointCharts hH
    ContMDiff 𝓘(K, Fin n → K) 𝓘(K, Fin m → K) ω (rationalPoints.map f) :=
  contMDiff_rationalSchemePointsMap hG hH f.hom.hom

end Langlands.GroupScheme
