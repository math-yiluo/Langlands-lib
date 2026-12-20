import Langlands.Endoscopy.CoTempered.MixedKernel

/-! # Restriction of the normalized twist in the mixed exact sequence -/

namespace Langlands.Endoscopy.CoTempered
open Whittaker BaseChange

universe g r t

/-- The Whittaker normalization on the middle term agrees with the kernel
normalization, so the twisted distributions add with positive signs. -/
theorem mixedKernel : MixedKernelStatement.{g,r,t} := by
  intro G _ _ _ _ _ _ _ _ μ _ _ θ N χ U _ _ V W _ _ _ _ δ I π hd hi hp j q
    hj hq hex hirr hπ Ωd Ωi S T hspan A hA
  let ℓ := functionalsComap j Ωi
  have hℓ : ℓ ≠ 0 := by
    intro hz
    have hm : Ωi ∈ LinearMap.range (functionalsComap (N := N) (θ := χ) q) := by
      rw [functionalsComap_range_eq_ker N χ j q hq hex]
      exact hz
    obtain ⟨m, hm⟩ := hm
    apply T.nonzero
    rw [← hm, hπ m, map_zero]
  have hfix (v : U) : ℓ.val (S.op v) = ℓ.val v := by
    obtain ⟨c, hc⟩ := hspan ℓ
    rw [hc]
    change c * Ωd.val (S.op v) = c * Ωd.val v
    rw [S.normalized]
  have hinj : Function.Injective (coefficientMap δ ℓ) := by
    intro y z hyz
    apply (modelEquiv δ ℓ (fun h => hℓ (Subtype.ext h))).toLinearEquiv.injective
    exact Subtype.ext hyz
  have hqT (v : V) : q (T.op v) = A (q v) := (hA.2.2 q v).symm
  have hjS (x : U) : T.op (j x) = j (S.op x) := by
    have hqj : q (j x) = 0 := by
      change j x ∈ q.toLinearMap.ker
      rw [← hex]
      exact ⟨x, rfl⟩
    have hm : T.op (j x) ∈ j.toLinearMap.range := by
      rw [hex]
      change q (T.op (j x)) = 0
      rw [hqT, hqj, map_zero]
    obtain ⟨y, hy⟩ := hm
    change j y = T.op (j x) at hy
    rw [← hy]
    apply congrArg j
    apply hinj
    ext g
    obtain ⟨a, rfl⟩ := θ.surjective g
    change Ωi.val (j (δ (θ a) y)) = ℓ.val (δ (θ a) (S.op x))
    rw [j.isIntertwining, hy, ← T.intertwine, T.normalized, ← S.intertwine, hfix]
    change Ωi.val (I a (j x)) = Ωi.val (j (δ a x))
    rw [j.isIntertwining]
  exact ⟨hjS, twistedDistribution_shortExact μ hd hi hp j q hj hq hex
    S.op.toLinearMap T.op.toLinearMap A.toLinearMap (LinearMap.ext hjS) (LinearMap.ext hqT)⟩

end Langlands.Endoscopy.CoTempered
