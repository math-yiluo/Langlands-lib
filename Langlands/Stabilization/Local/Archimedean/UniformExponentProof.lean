import Langlands.Stabilization.Local.Archimedean.UniformExponent
import Langlands.Stabilization.Local.Archimedean.DiscriminantBoundProof

/-! # One discriminant exponent for all operators in MW IX.8.2

Choose the exponent on a finite set of generators. The identity (6) absorbs the
coefficients of the expansion of an arbitrary operator into the test functions. -/

namespace Langlands.Stabilization.Local.Archimedean

universe u v w x

/-- The supremum of the exponents from (5) for the generators works for every
operator and every test function. -/
theorem uniformExponent : UniformExponentStatement.{u,v,w,x} := by
  intro E _ _ _ u reg hu R A _ act hmul hloc Zc hc k Us hgen F zact φ hφ hbd
  choose Ns hNs using fun i => hbd (Us i)
  let N := Finset.univ.sup Ns
  refine ⟨N, fun U f => ?_⟩
  obtain ⟨zs, hU⟩ := hgen U
  let g := fun i => act (Us i) (φ (zact (zs i) f))
  have hexp (X) (hX : X ∈ u ∩ reg) : act U (φ f) X = ∑ i, g i X := by
    rw [hU, map_sum, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hmul _ _ _ X hX]
    exact hloc (Us i) _ _ (fun Y hY => (hφ (zs i) f Y hY).symm) X hX
  have hg (i) : IsBoundedWithExponent u reg R N (g i) :=
    (hNs i (zact (zs i) f)).mono hu (Finset.Subset.refl R)
      (Finset.le_sup (f := Ns) (Finset.mem_univ i))
  choose c hc using hg
  refine ⟨∑ i, c i, fun X hX => ?_⟩
  rw [hexp X hX]
  calc ‖∑ i, g i X‖ * rootDiscriminant R X ^ N
      ≤ (∑ i, ‖g i X‖) * rootDiscriminant R X ^ N :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg (rootDiscriminant_nonneg _ _) _)
    _ = ∑ i, ‖g i X‖ * rootDiscriminant R X ^ N := Finset.sum_mul _ _ _
    _ ≤ ∑ i, c i := Finset.sum_le_sum fun i _ => hc i X hX

end Langlands.Stabilization.Local.Archimedean
