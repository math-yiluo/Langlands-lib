import Langlands.Stabilization.Conventions.AuxiliaryDistributionStatement
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass
import Langlands.Endoscopy.SimultaneousTransfer.TransitionDensity

/-! # Change of auxiliary data on stable linear forms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Conventions

open Endoscopy.SimultaneousTransfer

/-- The action on stable distributions is the transpose of inverse descent. -/
theorem auxiliaryDistribution : AuxiliaryDistributionStatement := by
  intro F _ _ _ _ _ H J K V _ _ _ _ _ _ _ _ _ _ θ φ σ ψ E B S T L I align coh h k lc lc'
  constructor
  · intro f p q hq
    exact L.tests_apply f ((align.base_eq _).trans hq)
  obtain ⟨b, ⟨hb, he⟩, uniq⟩ := align.descent h k coh stableCovariance transitionClass
    transitionDensity lc lc'
  refine ⟨b, ⟨hb, he, ?_⟩, fun c hc => uniq c ⟨hc.1, hc.2.1⟩⟩
  refine ⟨b.symm.dualMap, ⟨?_, ?_⟩, ?_⟩
  · intro δ x
    rw [LinearEquiv.dualMap_apply, b.symm_apply_apply]
  · intro p q hp
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [LinearEquiv.dualMap_apply, b.symm_apply_apply, LinearMap.smul_apply, he p q hp,
      smul_eq_mul, inv_mul_cancel_left₀ (L.weight p.val q.val).ne_zero]
  · intro e he'
    apply LinearEquiv.ext
    intro δ
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := b.surjective y
    rw [he'.1, LinearEquiv.dualMap_apply, b.symm_apply_apply]

end Langlands.Stabilization.Conventions
