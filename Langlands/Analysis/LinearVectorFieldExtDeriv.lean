import Mathlib.Analysis.Calculus.DifferentialForm.VectorField
import Langlands.LinearAlgebra.AlternatingBracketSum

/-!
# The exterior derivative evaluated on linear vector fields

For continuous linear maps `T₀, …, T_q : E → E`, viewed as vector fields, and a form `ω`
differentiable at `x`, the exterior derivative `dω(x)(T₀ x, …, T_q x)` is
`∑_j (-1)^j D(y ↦ ω(y)(T₀ y, …, T̂_j y, …))(x)(T_j x)` plus the bracket terms
`∑_{i < j} (-1)^j ω(x)(T₀ x, …, T_{i-1} x, [T_i, T_j](x), T_{i+1} x, …, T̂_j x, …)`, where the Lie
bracket of the linear vector fields is `[T_i, T_j](x) = T_j(T_i x) - T_i(T_j x)`. The sums are
indexed exactly as in the Library's Chevalley–Eilenberg differential
`Langlands.Archimedean.chevalleyEilenbergDifferential`.
-/

set_option autoImplicit false

namespace Langlands

open Finset VectorField

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The exterior derivative of a form on a tuple of linear vector fields, with the bracket
terms written in the indexing of the Chevalley–Eilenberg differential. -/
theorem extDeriv_apply_linearVectorField {q : ℕ} {ω : E → E [⋀^Fin q]→L[𝕜] F} {x : E}
    (hω : DifferentiableAt 𝕜 ω x) (T : Fin (q + 1) → E →L[𝕜] E) :
    extDeriv ω x (fun k => T k x) =
      (∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) •
          fderiv 𝕜 (fun y => ω y (Fin.removeNth j (fun k => T k y))) x (T j x)) +
        ∑ j : Fin (q + 1), ∑ i ∈ univ.filter (fun i : Fin q => (i : ℕ) < j),
          ((-1 : ℤ) ^ (j : ℕ)) • ω x (Function.update (Fin.removeNth j (fun k => T k x)) i
            (T j (T i.castSucc x) - T i.castSucc (T j x))) := by
  cases q with
  | zero =>
    rw [extDeriv_apply_vectorField_of_pairwise_commute (V := fun k => ⇑(T k)) hω
      (fun k => (T k).differentiableAt) (fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim)]
    simp
  | succ q =>
    have hB := sum_update_removeNth_eq_neg_sum_vecCons (ω x).toAlternatingMap
      (fun a b => T b (T a x) - T a (T b x)) (fun k => T k x)
    simp only [ContinuousAlternatingMap.coe_toAlternatingMap] at hB
    rw [extDeriv_apply_vectorField (V := fun k => ⇑(T k)) hω (fun k => (T k).differentiableAt),
      hB, sub_eq_add_neg]
    simp [lieBracket_eq]

end Langlands
