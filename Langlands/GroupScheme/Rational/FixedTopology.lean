import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.GroupScheme.AlgebraicGaloisPointDescent

/-! # The subspace topology on Galois-fixed points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

open Langlands.AlgebraicGeometry.PointTopology GaloisPointComparison

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left]
  [TopologicalSpace k] [TopologicalSpace L]

local instance baseTopology : TopologicalSpace (G.affinePoints (CommAlgCat.of k k)) :=
  G.affinePointsTopologicalSpace _
local instance extensionTopology : TopologicalSpace (G.affinePoints (CommAlgCat.of k L)) :=
  G.affinePointsTopologicalSpace _
local instance rationalTopology : TopologicalSpace (rationalPoints G) :=
  rationalPointTopology k G.X

/-- If the ground field has the induced topology, so do the points of an affine group. -/
theorem isEmbedding_extend (h : IsInducing (algebraMap k L)) :
    IsEmbedding (extend k L G) := by
  refine ⟨?_, extend_injective k L G⟩
  apply (G.isEmbedding_affinePointEvaluation (CommAlgCat.of k L)).isInducing.of_comp_iff.mp
  have he : IsInducing (Pi.map (fun _ : Γ(G.X.left, ⊤) => algebraMap k L)) :=
    IsInducing.piMap (fun _ => h)
  convert he.comp (G.isEmbedding_affinePointEvaluation (CommAlgCat.of k k)).isInducing using 1
  funext x a
  exact G.affinePointEvaluation_map (CommAlgCat.ofHom (Algebra.ofId k L)) x a

/-- The extension equivalence onto the fixed subgroup, with its subspace topology.
The Galois extension may be infinite. -/
def rationalFixedHomeomorph [IsGalois k L] (h : IsInducing (algebraMap k L)) :
    rationalPoints G ≃ₜ* fixedSubgroup k L G := by
  let e := (rationalCoeffEquiv k G).trans (algebraicFixedEquiv k L G)
  have hr : IsInducing (rationalCoeffEquiv k G) := by
    convert (rationalPointsAffineHomeomorph G).isEmbedding.isInducing using 1
    funext x
    exact rationalCoeffEquiv_eq k G x
  have he : IsInducing e := IsInducing.subtypeVal.of_comp_iff.mp
    ((isEmbedding_extend k L G h).isInducing.comp hr)
  exact { e, e.toEquiv.toHomeomorphOfIsInducing he with }

@[simp] theorem rationalFixedHomeomorph_val [IsGalois k L] (h : IsInducing (algebraMap k L))
    (x : rationalPoints G) :
    (rationalFixedHomeomorph k L G h x).val = extend k L G (rationalCoeffEquiv k G x) := rfl

end Langlands.GroupScheme.GaloisPoint
