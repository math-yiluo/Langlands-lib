import Langlands.Global.CurvePlaceCompletedTensorEquiv
import Langlands.Global.CurvePlaceCompletionLocalField
import Langlands.Global.AdelicFunctoriality.NormReduction

/-!
# Local extensions of completions at curve places

For a finite extension `L/K` of function fields over a finite field and a
place `q` of `L` above a place `p` of `K`, the completion of `L` at `q` is a
valued extension of the completion of `K` at `p`, separable when `L/K` is,
and the image of a global norm in the completion at `p` is the product of the
local norms at the places above `p`.
-/

noncomputable section

universe u

open IsDedekindDomain ValuativeRel
open scoped TensorProduct WithZero Langlands.Global.CurvePlaceCompletionExtension

namespace Langlands.Global.CurvePlaceLocalExtension

open CurvePlaceCompletionExtension CurvePlaceCompletedIntegersExtension
  CurvePlaceCompletedTensorEquiv

variable {k K L : Type u} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra K L]
  [FiniteDimensional K L] [Finite k]
  [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [IsScalarTower k K L]
  (p : AlgebraicCurve.Place k K) (q : CurvePlacesAbove k L p)

/-- The ramification index of an upper place is positive. -/
theorem ramificationIdx_ne_zero :
    q.1.heightOneSpectrum.asIdeal.ramificationIdx p.toValuationSubring ≠ 0 := by
  intro h
  have hpos : 0 < Module.finrank (curvePlaceCompletion p) (curvePlaceCompletion q.1) :=
    Module.finrank_pos
  rw [localDegree_eq p q, h, zero_mul] at hpos
  exact lt_irrefl 0 hpos

/-- The valuation of the upper completion extends that of the lower completion. -/
instance hasExtension :
    Valuation.HasExtension (valuation (curvePlaceCompletion p))
      (valuation (curvePlaceCompletion q.1)) := by
  constructor
  have he := ramificationIdx_ne_zero p q
  have h1 : (valuation (curvePlaceCompletion p)).IsEquiv
      (Valued.v : Valuation (curvePlaceCompletion p) ℤᵐ⁰) := ValuativeRel.isEquiv _ _
  have h2 : (valuation (curvePlaceCompletion q.1)).IsEquiv
      (Valued.v : Valuation (curvePlaceCompletion q.1) ℤᵐ⁰) := ValuativeRel.isEquiv _ _
  refine h1.trans ?_
  intro x y
  change Valued.v x ≤ Valued.v y ↔
    valuation (curvePlaceCompletion q.1) (completionMap p q x) ≤
      valuation (curvePlaceCompletion q.1) (completionMap p q y)
  rw [h2.le_iff_le, valuation_completionMap, valuation_completionMap]
  exact (pow_le_pow_iff_left₀ zero_le zero_le he).symm

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [IsScalarTower k K L] in
/-- Every element of the upper completion is a lower-completion combination of images
of elements of `L`. -/
theorem mem_of_forall_algebraMap_mem (S : Subalgebra (curvePlaceCompletion p)
      (curvePlaceCompletion q.1))
    (hS : ∀ y : L, algebraMap L (curvePlaceCompletion q.1) y ∈ S)
    (x : curvePlaceCompletion q.1) : x ∈ S := by
  obtain ⟨z, rfl⟩ := tensorMap_surjective p q x
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
      rw [tensorMap_tmul]
      have : completionMap p q c * algebraMap L (curvePlaceCompletion q.1) y =
          c • algebraMap L (curvePlaceCompletion q.1) y := by
        rw [Algebra.smul_def]
        rfl
      rw [this]
      exact S.smul_mem (hS y) c
  | add z w hz hw => rw [map_add]; exact S.add_mem hz hw

omit [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K] [FunctionField k K]
  [IsScalarTower k K L] in
/-- A finite separable extension has separable completed local extensions. -/
theorem isSeparable [Algebra.IsSeparable K L] :
    Algebra.IsSeparable (curvePlaceCompletion p) (curvePlaceCompletion q.1) := by
  rw [← separableClosure.eq_top_iff, eq_top_iff]
  intro x _
  have hS := mem_of_forall_algebraMap_mem p q
    (separableClosure (curvePlaceCompletion p) (curvePlaceCompletion q.1)).toSubalgebra
    (fun y => by
      change IsSeparable (curvePlaceCompletion p) (algebraMap L (curvePlaceCompletion q.1) y)
      have hy : IsSeparable K (algebraMap L (curvePlaceCompletion q.1) y) :=
        (Algebra.IsSeparable.isSeparable K y).map
          (IsScalarTower.toAlgHom K L (curvePlaceCompletion q.1))
          (algebraMap L (curvePlaceCompletion q.1)).injective
      exact hy.tower_top (curvePlaceCompletion p))
    x
  exact hS

/-- The image of the global norm in the lower completion is the product of the local
norms over all upper places. -/
theorem algebraMap_norm_eq_prod (a : L) :
    algebraMap K (curvePlaceCompletion p) (Algebra.norm K a) =
      ∏ q : CurvePlacesAbove k L p,
        Algebra.norm (curvePlaceCompletion p) (algebraMap L (curvePlaceCompletion q.1) a) := by
  rw [← AdelicFunctoriality.norm_baseChange,
    ← Algebra.norm_eq_of_algEquiv (allTensorEquiv (L := L) p),
    AdelicFunctoriality.norm_pi]
  simp only [allTensorEquiv_one_tmul]

end Langlands.Global.CurvePlaceLocalExtension
