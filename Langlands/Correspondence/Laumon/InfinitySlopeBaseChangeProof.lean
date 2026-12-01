import Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange
import Langlands.Correspondence.Laumon.InfinityMonodromyProperties
import Langlands.Correspondence.Laumon.LocalTermsSwan

/-!
# The slopes at `∞` under a finite extension of the constants

This module proves `InfinitySlopeBaseChangeStatement`: for finite fields `k ⊆ k₁`, a prime `ℓ`
different from the characteristic of `k`, a bounded constructible complex `K` on the affine line
over `k` and integers `n`, the slope summands of the local monodromy at `∞` of the pullback
`K_{k₁}` have the dimensions of those of the local monodromy of `K`. The local monodromy of
`K_{k₁}` is the restriction of that of `K` along `laurentGaloisMap k k₁`
(`nonempty_equiv_infinityMonodromy_baseChange`), and this restriction preserves the slope
summands because `k₁((t))` is unramified over `k((t))`
(`slopeSummand_restrict_laurentGaloisMap`).
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **The slopes at `∞` do not change under a finite extension of the constants.** -/
theorem infinitySlopeBaseChange : InfinitySlopeBaseChangeStatement.{u} := by
  intro k _ _ ℓ _ _ k₁ _ _ _ K n μ
  obtain ⟨e⟩ := nonempty_equiv_infinityMonodromy_baseChange k ℓ k₁ K n
  rw [← slopeSummand_restrict_laurentGaloisMap k k₁ (infinityMonodromy k ℓ K n) μ,
    ← slopeSummand_map_equiv (MonoidHom.id _) e μ]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

end Langlands.Henniart.Laumon
