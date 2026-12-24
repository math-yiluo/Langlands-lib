import Langlands.Endoscopy.TransferFactor.AdelicPairingStatement

/-! # The ratio identity for the adelic Tate–Nakayama pairing -/

open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Global
open Langlands.Stabilization.Elliptic Langlands.Endoscopy.LocalDuality

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem adelicPairing : AdelicPairingStatement := by
  intro hTN hnat F _ _ G G₀ p a b r κ κa κb ha hb y y' d d' hd hd'
  obtain ⟨e, he, -⟩ := (hTN F r.U r.quotient.isTorus).2
  have hl := (he _ κ d).2
    (hnat r.left (p.choice a).scPreimage_isTorus r.quotient.isTorus κ κa ha y d hd)
  have hr := (he _ κ d').2
    (hnat r.right (p.choice b).scPreimage_isTorus r.quotient.isTorus κ κb hb y' d' hd')
  have hv : e (r.mu y y') (component _ κ) = d' / d := by
    rw [RelativeTorus.mu, map_inv, map_mul, map_inv, MonoidHom.mul_apply,
      MonoidHom.inv_apply, hl, hr, div_eq_mul_inv, mul_comm]
  refine ⟨fun v => ?_, fun γT δ γT' δ' hy hy' => ?_⟩
  · rw [← he, hv, eq_comm]
  · exact ⟨r.mu y y', ⟨y, y', hy, hy', rfl⟩, (he _ κ _).1 hv⟩

end Langlands.Endoscopy.TransferFactor.Global
