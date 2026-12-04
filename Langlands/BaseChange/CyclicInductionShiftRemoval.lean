import Langlands.BaseChange.CyclicInductionIwahoriContraction
import Langlands.BushnellKutzko.CriticalDerivedSymbols
import Langlands.BushnellKutzko.FundamentalStratumLevelCore

/-! # Removing a topologically unipotent factor from a lattice-chain shift -/

noncomputable section

namespace Langlands.BaseChange

open Filter Langlands.BushnellKutzko Langlands.Unramified
open scoped Topology

universe u

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}

local notation "K" => F.Carrier
local notation "O" => F.canonicalTopologicalData.Integers
local notation "V" => (Fin (r + 1) → F.Carrier)
local notation "A" => Module.End K V
local notation "ρ" => Matrix.GeneralLinearGroup.toLin (R := K) (n := Fin (r + 1))

/-- Large enough prime-power iterates of the commuting factors separate the same
lattice-chain translation from the factor which converges to the identity. -/
theorem eventually_prime_power_shifts_of_mul
    (L : LatticeChain O K V) (δ : Aˣ) (u : GeneralLinear (r + 1) K)
    (hTop : Tendsto (fun s : ℕ => u ^ (p ^ s)) atTop (𝓝 1)) (hComm : Commute δ (ρ u))
    (d : ℤ) (hShift : CriticalDerived.Shifts L d (δ * ρ u)) :
    ∀ᶠ s in atTop, CriticalDerived.Shifts L (((p ^ s : ℕ) : ℤ) * d) (δ ^ (p ^ s)) := by
  let U := unitSubgroup F L 0
  have hU : (U : Set (GeneralLinear (r + 1) K)) ∈ 𝓝 1 :=
    (isOpen_unitSubgroup F L 0).mem_nhds U.one_mem
  filter_upwards [hTop.eventually hU] with s hSmall
  have hOrder := (L.mem_unitFiltration_zero).mp ((mem_unitSubgroup F L 0 _).mp hSmall)
  have hUShift : CriticalDerived.Shifts L 0 ((ρ u) ^ (p ^ s)) := by
    rw [← map_pow]
    exact ⟨(L.mem_order_iff_mem_endFiltration).mp hOrder.1,
      by simpa only [neg_zero] using (L.mem_order_iff_mem_endFiltration).mp hOrder.2⟩
  have hPow := hShift.pow (p ^ s)
  rw [hComm.mul_pow] at hPow
  simpa only [neg_zero, add_zero, mul_inv_cancel_right] using hPow.mul hUShift.inv

/-- A positive Iwahori factor which commutes with the first factor can be removed
from a lattice-chain shift after taking sufficiently large prime powers. -/
def CyclicInductionShiftRemovalStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (L : LatticeChain F.canonicalTopologicalData.Integers F.Carrier (Fin (r + 1) → F.Carrier))
    (δ : (Module.End F.Carrier (Fin (r + 1) → F.Carrier))ˣ)
    (u : GeneralLinear (r + 1) F.canonicalTopologicalData.Integers),
    (∀ i j : Fin (r + 1), j < i → u.val i j ∈ IsLocalRing.maximalIdeal
      F.canonicalTopologicalData.Integers) →
    (∀ i, u.val i i - 1 ∈ IsLocalRing.maximalIdeal F.canonicalTopologicalData.Integers) →
    let g := Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype u)
    Commute δ g → ∀ d : ℤ, CriticalDerived.Shifts L d (δ * g) →
      ∀ᶠ s : ℕ in atTop, CriticalDerived.Shifts L (((p ^ s : ℕ) : ℤ) * d) (δ ^ (p ^ s))

theorem cyclicInductionShiftRemoval : CyclicInductionShiftRemovalStatement.{u} := by
  intro p _ F r L δ u hLower hDiagonal
  dsimp only
  intro hComm d hShift
  exact eventually_prime_power_shifts_of_mul F L δ _
    (tendsto_prime_powers_of_upper_unipotent_reduction F u hLower hDiagonal) hComm d hShift

end Langlands.BaseChange
