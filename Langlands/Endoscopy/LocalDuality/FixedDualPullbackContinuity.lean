import Langlands.Endoscopy.LocalDuality.TorusRestriction

/-! # Continuity of pullback on fixed dual points -/

namespace Langlands.Endoscopy.LocalDuality

open Representation

universe u v w

variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}

/-- Each coordinate after pullback is a coordinate before pullback. -/
theorem continuous_fixedDualPullback (f : IntertwiningMap ρ τ) :
    Continuous (fixedDualPullback f) := by
  apply (continuous_induced_rng (f := coordinates ρ)).mpr
  refine continuous_pi fun x => ?_
  exact (continuous_apply (f x)).comp (show Continuous (coordinates τ) from continuous_induced_dom)

end Langlands.Endoscopy.LocalDuality
