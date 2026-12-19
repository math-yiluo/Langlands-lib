import Langlands.Endoscopy.Tempered.WeylRestrictionStatement

/-! # Restricting a normalized Weyl operator along a coset -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Filter MeasureTheory GenericIntertwining
open scoped _root_.Topology

universe g h v t

/-- The normalized Weyl operators of two section models agree after `p` at `x` and `b`,
and the same holds for their self-maps when the Levi actions commute with `p` and `p'`. -/
theorem weylRestriction : WeylRestrictionStatement.{g, h, v, t} := by
  intro G _ _ _ _ H _ _ _ _ P Q w u ι e hι hιe _ _ μ ν q hμ hq V _ _ X _ _ π σ R T K L s S r
    hS hsS h0S hr hP hQ hσ hcof p hp f a x b hf ha hfa
  have heval : p (P.eval (w.act (π 0)) (R 0 (f 0)) x) =
      Q.eval (u.act (σ 0)) (T 0 (a 0)) b := by
    apply smoothBidual_injective_of_compact_cofinal hcof (σ 0) hσ
    apply Subtype.ext
    apply LinearMap.ext
    intro ℓ
    change ℓ.val (p _) = ℓ.val _
    -- The test vector `ℓ ∘ p` of the larger inducing representation at zero.
    let ℓ' : SmoothDual (π 0) := ⟨ℓ.val.comp p, hp ℓ⟩
    let α : ℂ → ℂ := fun z => ℓ'.val (P.eval (w.act (π z)) (R z (f z)) x)
    let β : ℂ → ℂ := fun z => ℓ.val (Q.eval (u.act (σ z)) (T z (a z)) b)
    obtain ⟨hαm, hαc⟩ := hP.regular f hf x ℓ'
    obtain ⟨hβm, hβc⟩ := hQ.regular a ha b ℓ
    -- Near `s` the two scalar Weyl integrals agree, and `r` cancels.
    have hgerm : LocalCoefficientGerm 1 α β s := by
      filter_upwards [hP.integral, hQ.integral, hP.smooth ℓ', hQ.smooth ℓ, hfa, hr] with
        z hPz hQz hℓ'z hℓz hfaz hrz
      obtain ⟨F, hF, hFi⟩ := hPz (f z) x
      obtain ⟨F', hF', hF'i⟩ := hQz (a z) b
      have hcomp : ∀ y, ℓ.val (F' y) = ℓ'.val (F (q y)) := by
        intro y
        induction y using Quotient.inductionOn with
        | h y =>
          rw [hF', hq, hF]
          have hy := hfaz (u.rep⁻¹ * y)
          rw [map_mul, map_inv, hι, hιe] at hy
          change _ = ℓ.val (p _)
          rw [hy]
      have hint : ∫ y, ℓ.val (F' y) ∂ν = ∫ y, ℓ'.val (F y) ∂μ := by
        rw [← hμ, integral_map_equiv q (fun y => ℓ'.val (F y))]
        exact integral_congr_ae (Eventually.of_forall hcomp)
      have h1 := (hFi ⟨ℓ'.val, hℓ'z⟩).2
      have h2 := (hF'i ⟨ℓ.val, hℓz⟩).2
      change ∫ y, ℓ'.val (F y) ∂μ = ℓ'.val (r z • _) at h1
      change ∫ y, ℓ.val (F' y) ∂ν = ℓ.val (r z • _) at h2
      rw [map_smul, smul_eq_mul] at h1 h2
      change 1 * β z = α z
      rw [one_mul]
      exact mul_left_cancel₀ hrz (h2.symm.trans (hint.trans h1))
    -- Continue the germ identity to zero and use continuity there.
    have h0 := hgerm.continueOn hS hsS h0S (MeromorphicOn.const 1) hαm hβm
    have hlim := tendsto_nhds_unique_of_eventuallyEq
      (hβc.tendsto.mono_left nhdsWithin_le_nhds) (hαc.tendsto.mono_left nhdsWithin_le_nhds)
      (h0.mono fun z hz => (one_mul (β z)).symm.trans hz)
    exact hlim.symm
  refine ⟨heval, ?_⟩
  intro A B p' hcomm
  rw [Lift.selfMap_eval, Lift.selfMap_eval, ← heval]
  exact LinearMap.congr_fun hcomm (P.eval (w.act (π 0)) (R 0 (f 0)) x)

end Langlands.Endoscopy.Tempered
