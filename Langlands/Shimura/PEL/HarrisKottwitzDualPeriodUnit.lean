import Langlands.Shimura.PEL.HarrisKottwitzCrystalPeriodBasis
import Langlands.Geometry.FormalGroup.DieudonneIsocrystal

/-! # A Witt unit for the multiplier of a period pairing -/

noncomputable section

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

open Matrix
open private lang from Langlands.Shimura.PEL.HarrisKottwitzCrystalPeriodBasis

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "σ" => WittVector.FractionRing.frobenius p k

theorem sigma_fraction (n : ℕ) (x : W) :
    (σ)^[n] (algebraMap W L x) = algebraMap W L (sigma p k n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, sigma_succ]
    exact IsFractionRing.ringEquivOfRingEquiv_algebraMap (WittVector.frobeniusEquiv p k) _

variable [IsAlgClosed k] (r : ℕ) (hr : 0 < r) (u : (WittVector p k)ˣ)

include hr in
theorem exists_periodUnit : ∃ d : Wˣ, u.val * sigma p k r d.val = d.val := by
  let A : GL Unit W := Units.map (Matrix.scalar Unit).toMonoidHom u⁻¹
  obtain ⟨Y,hY⟩ := lang r hr A
  have hy : Y.val () () * Y.inv () () = 1 := by
    simpa [Matrix.mul_apply] using congrArg (fun M : Matrix Unit Unit W => M () ()) Y.val_inv
  refine ⟨⟨_, _, hy, (mul_comm _ _).trans hy⟩, ?_⟩
  have he : sigma p k r (Y.val () ()) = Y.val () () * (u⁻¹).val := by
    change ((sigma p k r).toRingHom.mapMatrix Y.val) () () = _
    rw [hY, Matrix.mul_apply, Fintype.sum_unique]
    simp [A]
  change u.val * sigma p k r (Y.val () ()) = Y.val () ()
  rw [he, mul_left_comm, Units.mul_inv, mul_one]

/-- Scaling the pairing by the inverse of this unit removes its period multiplier. -/
def periodUnit : Wˣ := (exists_periodUnit r hr u).choose

theorem periodUnit_spec : algebraMap W L u.val *
    (σ)^[r] (algebraMap W L (periodUnit r hr u).val) = algebraMap W L (periodUnit r hr u).val := by
  rw [sigma_fraction, ← map_mul, show u.val * sigma p k r (periodUnit r hr u).val =
    (periodUnit r hr u).val from (exists_periodUnit r hr u).choose_spec]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
