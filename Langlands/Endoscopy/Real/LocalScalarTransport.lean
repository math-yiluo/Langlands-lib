import Langlands.Endoscopy.Real.MezoProductStatement

/-! # Transport of a local character identity between real places -/

set_option autoImplicit false

namespace Langlands.Endoscopy.Real

universe u v

/-- An identification preserving both forms carries a nonzero stable test and
preserves the unique scalar relating the twisted form to the stable one. -/
theorem localScalarTransport : LocalScalarTransportStatement.{u,v} := by
  intro P Q e c htw hst htest hc
  obtain ⟨x, hx⟩ := htest
  have hstable (t : P.Test) : Q.stable (e t) = P.stable t := LinearMap.congr_fun hst t
  have hne : Q.stable (e x) ≠ 0 := (hstable x).trans_ne hx
  have hq : Q.twisted = c • Q.stable := by
    apply LinearMap.ext
    intro y
    obtain ⟨t, rfl⟩ := e.surjective y
    rw [LinearMap.smul_apply, hstable]
    exact (LinearMap.congr_fun htw t).trans (LinearMap.congr_fun hc t)
  refine ⟨⟨e x, hne⟩, hq, ?_⟩
  intro b hb
  exact mul_right_cancel₀ hne (LinearMap.congr_fun (hb.symm.trans hq) (e x))

end Langlands.Endoscopy.Real
