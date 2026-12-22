import Langlands.GroupScheme.TensorGaloisPoint
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Topology.LocallyConstant.Basic

/-! # Galois action on points over a tensor product -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry GroupScheme TensorGaloisPoint
open scoped TensorProduct CategoryTheory.MonObj

universe u

set_option autoImplicit false

/-- Local constancy and descent for the geometric points used in the
adelic torsor construction, with an arbitrary test algebra. -/
def TensorActionStatement : Prop :=
  ∀ (k K A : Type u) [Field k] [Field K] [Algebra k K] [IsGalois k K]
    [CommRing A] [Algebra k A] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (x : Lie.AffinePoints G (K ⊗[k] A)),
    IsLocallyConstant (fun σ : K ≃ₐ[k] K => conjugate k K A G σ x) ∧
    (x ∈ (extend k K A G).range ↔ ∀ σ : K ≃ₐ[k] K, conjugate k K A G σ x = x)

end Langlands.Stabilization.Singular
