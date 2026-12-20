import Langlands.Endoscopy.Weighted.StableLiftDescent

/-! # Stable descent by recursion through the proper lifts -/

namespace Langlands.Endoscopy.Weighted

universe u v z k

/-- Stable values of vanishing raw values vanish, and under coherence of the inner
sums the stable value at each node is its base inner sum. Both parts are proved by
strong induction on the dimension, which decreases along each proper lift. -/
theorem stableLiftDescent : StableLiftDescentStatement.{u,v,z,k} := by
  intro α H raw
  constructor
  · intro hraw i
    induction i using (measure H.dim).wf.induction with
    | h i ih =>
      rw [H.stable_eq, hraw i, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun s _ => by
        rw [ih (H.child i s) (H.decrease i s), mul_zero]
  · intro T _ D _ A V hcoh hraw i
    induction i using (measure H.dim).wf.induction with
    | h i ih =>
      have hsum : ∑ s, (H.index i s : ℂ)⁻¹ * H.stable raw (H.child i s) =
          ∑ s, (H.index i s : ℂ)⁻¹ * (V i).value ((A i).lifts (some s)) :=
        Finset.sum_congr rfl fun s _ => by
          rw [ih (H.child i s) (H.decrease i s), hcoh i s]
      rw [H.stable_eq, hraw i, (V i).sum_eq, (A i).expand, hsum, add_sub_cancel_right]

end Langlands.Endoscopy.Weighted
