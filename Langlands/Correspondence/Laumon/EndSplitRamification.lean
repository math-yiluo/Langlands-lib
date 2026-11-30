import Langlands.Correspondence.Laumon.EndProjectiveStalk
import Langlands.Correspondence.Laumon.SplitCurveRamification

/-!
# Ramification index one over the ends of the projective line

`ramificationIndex_eq_one_of_forall_algHom_mem_endField` specializes
`ramificationIndex_eq_one_of_forall_algHom_mem_range` to a finite cover `f : Y ⟶ ℙ¹` and a closed
point `y` over the point of an end `e`, with `H = endRing κ`, `F = endField κ` and
`Ω̄ = AlgebraicClosure (endGenericClosure κ)`.
-/

noncomputable section

universe u

open AlgebraicGeometry IsLocalRing Polynomial

namespace Langlands.Henniart.Laumon

attribute [local instance] curveStalkFunctionFieldAlgebra

variable (κ : Type u) [Field κ] {Y : Scheme.{u}} [Y.Over (Spec (.of κ))]
  [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ))] [IsIntegral Y]
  (f : Y ⟶ ProjectiveLine (Spec (.of κ))) [IsFinite f]
  (hgen : f (genericPoint Y) = genericPoint (ProjectiveLine (Spec (.of κ))))
  (hsep : letI := (f.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable (ProjectiveLine (Spec (.of κ))).functionField Y.functionField)
  (y : Y) (hy : IsClosed {y}) [IsLocallyNoetherian Y]

/-- The algebraic closure of the separable generic closure of the end field, the field of
values of the geometric points at the ends. -/
abbrev EndClosure := AlgebraicClosure (endGenericClosure κ)

include hsep hy in
/-- **Ramification index `1` over an end of `ℙ¹` for split covers.** Let `y` be a closed point of
`Y` over the point of `ℙ¹` at the end `e`. Suppose that for every `κ(ℙ¹)`-algebra structure on
`Ω̄ = EndClosure κ` extending `𝒪_{ℙ¹,e} → endRing κ → endField κ → Ω̄`, every
`κ(ℙ¹)`-embedding of `κ(Y)` into `Ω̄` takes values in the end field. Then `f` has ramification
index `1` at `y`. -/
theorem ramificationIndex_eq_one_of_forall_algHom_mem_endField (e : FourierEnd)
    (hfy : f y = endProjectivePoint κ e)
    (hsplit : ∀ _alg : Algebra (ProjectiveLine (Spec (.of κ))).functionField (EndClosure κ),
      (∀ a, algebraMap _ (EndClosure κ) (algebraMap _ (ProjectiveLine (Spec (.of κ))).functionField
        a) = algebraMap (endField κ) (EndClosure κ)
          (algebraMap (endRing κ) (endField κ) (endStalkHom κ e a))) →
      letI := (f.functionFieldMap hgen).hom.toAlgebra
      ∀ τ : Y.functionField →ₐ[(ProjectiveLine (Spec (.of κ))).functionField] EndClosure κ,
        ∀ b, τ b ∈ (algebraMap (endField κ) (EndClosure κ)).range) :
    f.ramificationIndex y = 1 :=
  ramificationIndex_eq_one_of_forall_algHom_mem_range κ f hgen hsep y hy
    (algebraMap (endField κ) (EndClosure κ)) hfy (endStalkHom κ e) (not_map_maximalIdeal_le_sq κ e)
    hsplit

end Langlands.Henniart.Laumon
