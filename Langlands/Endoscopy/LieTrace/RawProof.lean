import Langlands.Endoscopy.LieTrace.Raw

namespace Langlands.Endoscopy.LieTrace
open Weighted LieKernel

universe u

/-- Cancelling the common target discriminant restores the fourth term. -/
theorem rawMatching : RawMatchingStatement.{u} := by
  intro F K _ _ _ _ _ _ G H _ _ _ _ ψ D P Q f h hm y hr hn X Y hx hy he
  apply mul_left_cancel₀ hn
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans ?_ (((hm y hr).2.2 X Y).trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Kernel.J, dite_eq_left (hx i), rawFactor, ← mul_assoc,
      mul_left_comm _ (D.Δ y (X.point i)),
      mul_div_cancel₀ _ hn, mul_assoc]
    rfl
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Kernel.J, dite_eq_left (hy j), he j]
    rfl

end Langlands.Endoscopy.LieTrace
