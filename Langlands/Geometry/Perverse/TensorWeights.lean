import Langlands.Geometry.Perverse.WeilTensor
import Langlands.Geometry.Perverse.CohomologyWeights

/-! # Weight bounds for derived tensor and internal Hom -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- The upper weight bound is additive under derived tensor. An upper bound on the
source and a lower bound on the target give a lower bound on internal Hom and on
its geometric cohomology, with vanishing of fixed vectors in strictly positive weight. -/
def TensorWeightsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    (ι : PadicAlgCl ℓ →+* ℂ) (v w : ℝ) (K M : WeilComplex k ℓ X),
    K.IsMixedOfWeightsAtMost ι v →
      (M.IsMixedOfWeightsAtMost ι w → (weilTensor K M).IsMixedOfWeightsAtMost ι (v + w)) ∧
      (WeilWeightGE ι w M →
        WeilWeightGE ι (w - v) (weilHom K M) ∧
        ∀ i : ℤ, let H := (weilHom K M).cohomology i
          FrobeniusWeightGE ι (Nat.card k) (w - v + i) H ∧
          (v < w + i → ∀ x, H.frobenius x = x → x = 0))

end Langlands.Geometry.Perverse
