import Langlands.BaseChange.CyclicInductionShiftRemoval
import Langlands.BaseChange.CyclicInductionTameLatticeNormalization
import Langlands.BushnellKutzko.SubfieldLayerObstructions

/-! # Lattice-chain support for a tame cuspidal scalar -/

noncomputable section

namespace Langlands.BaseChange

open IsLocalRing Langlands.BushnellKutzko Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {r : ℕ}
  (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
  [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]

local notation "K" => F.Carrier
local notation "O" => F.canonicalTopologicalData.Integers
local notation "S" => subfieldIntegers F.Carrier E
local notation "V" => (Fin (r + 1) → F.Carrier)
local notation "M" => subfieldUnits K E V

private theorem charP_subfieldResidueField : CharP (ResidueField S) p := by
  let : CharP (ResidueField O) p := F.canonicalTopologicalData.residueCharP
  have hinj : Function.Injective (algebraMap O S) := by
    intro x y h
    apply Subtype.ext
    apply (algebraMap K E).injective
    exact congrArg (fun z : S => (z : E)) h
  let : IsLocalHom (algebraMap O S) :=
    (algebraMap_isIntegral_iff.mpr (inferInstance : Algebra.IsIntegral O S)).isLocalHom hinj
  exact charP_of_injective_ringHom (ResidueField.map (algebraMap O S)).injective p

set_option maxHeartbeats 3200000 in
/-- If a tame cuspidal scalar times a commuting positive-Iwahori factor shifts
a lattice chain by the prescribed amount, the extension field normalizes the chain. -/
theorem subfield_normalizes_of_cuspidal_mul_positiveIwahori
    (L : LatticeChain O K V) {π : O} (hπ : Irreducible π) {ϖ : S} (hϖ : Irreducible ϖ)
    (β : Eˣ) (e : ℕ) (ν d : ℤ) (b c a : Sˣ)
    (hβ : β = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν)
    (hRel : algebraMap O S π = (c : S) * ϖ ^ e)
    (ha : β ^ (e : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) = subfieldIntegerUnits E a)
    (haRes : Algebra.adjoin O {residue S (a : S)} = ⊤)
    (hCop : Int.gcd ν (e : ℤ) = 1) (hTame : Nat.Coprime p e)
    (g : GeneralLinear (r + 1) O)
    (hLower : ∀ i j : Fin (r + 1), j < i → g.val i j ∈ maximalIdeal O)
    (hDiagonal : ∀ i, g.val i i - 1 ∈ maximalIdeal O)
    (hComm : Commute (M β) (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype g)))
    (hShift : CriticalDerived.Shifts L d (M β * Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype g)))
    (hRelation : d * (e : ℤ) = (L.period : ℤ) * ν) :
    ∀ x : Eˣ, M x ∈ L.stabilizer := by
  let z := baseIntegerUnit E hπ.ne_zero
  let w := subfieldIntegerUnit E hϖ.ne_zero
  let f := subfieldIntegerUnits (F := K) E
  let u := Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype g
  have hTop := tendsto_prime_powers_of_upper_unipotent_reduction F g hLower hDiagonal
  obtain ⟨s, hs⟩ := (eventually_prime_power_shifts_of_mul F L (M β) u hTop hComm d hShift).exists
  let P := p ^ s
  let v : ℤ := (P : ℤ) * ν
  let d' : ℤ := (P : ℤ) * d
  have hShift' : CriticalDerived.Shifts L d' (M (β ^ P)) := by
    rw [map_pow]
    exact hs
  have hβ' : β ^ P = f (b ^ P) * w ^ v := by
    calc
      _ = (f b * w ^ ν) ^ P := congrArg (fun x : Eˣ => x ^ P) hβ
      _ = f (b ^ P) * w ^ v := by
        rw [mul_pow, map_pow, ← zpow_natCast (w ^ ν) P, ← zpow_mul]
        dsimp only [v]
        rw [mul_comm ν]
  have ha' : (β ^ P) ^ (e : ℤ) * z ^ (-v) = f (a ^ P) := by
    calc
      _ = (β ^ (e : ℤ)) ^ P * (z ^ (-ν)) ^ P := by
        congr 1
        · rw [← zpow_natCast β P, ← zpow_natCast (β ^ (e : ℤ)) P, ← zpow_mul, ← zpow_mul]
          rw [mul_comm (P : ℤ)]
        · rw [← zpow_natCast (z ^ (-ν)) P, ← zpow_mul]
          dsimp only [v]
          rw [mul_comm (P : ℤ) ν, neg_mul]
      _ = _ := by rw [← mul_pow, ha, map_pow]
  let : CharP (ResidueField S) p := charP_subfieldResidueField F E
  let : Finite (ResidueField S) := L.finite_subfieldResidueField E
  have hRes' : Algebra.adjoin O {residue S (↑(a ^ P) : S)} = ⊤ := by
    change Algebra.adjoin O {residue S (↑(a ^ (p ^ s)) : S)} = ⊤
    rw [Units.val_pow_eq_pow_val, map_pow, adjoin_prime_power_eq_adjoin O (ResidueField S) p _ s,
      haRes]
  have hCop' : Int.gcd v (e : ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast] at hCop ⊢
    dsimp only [v]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.coprime_mul_iff_left.mpr ⟨hTame.pow_left s, show Nat.Coprime ν.natAbs e from hCop⟩).gcd_eq_one
  have hRelation' : d' * (e : ℤ) = (L.period : ℤ) * v := by
    dsimp only [d', v]
    rw [mul_assoc, hRelation, mul_left_comm (P : ℤ)]
  exact subfield_normalizes_of_coprime_shifts E V L hπ hϖ (β ^ P) e v d' (b ^ P) c (a ^ P)
    hβ' hRel ha' hRes' hCop' hShift' hRelation'

/-- Tame cuspidal support at a shifting lattice chain. -/
def CyclicInductionCuspidalSupportStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (r : ℕ)
    (E : Type v) [Field E] [Algebra F.Carrier E] [FiniteDimensional F.Carrier E]
    [Module E (Fin (r + 1) → F.Carrier)] [IsScalarTower F.Carrier E (Fin (r + 1) → F.Carrier)]
    (L : LatticeChain F.canonicalTopologicalData.Integers F.Carrier (Fin (r + 1) → F.Carrier))
    (π : F.canonicalTopologicalData.Integers) (hπ : Irreducible π)
    (ϖ : subfieldIntegers F.Carrier E) (hϖ : Irreducible ϖ)
    (β : Eˣ) (e : ℕ) (ν d : ℤ) (b c a : (subfieldIntegers F.Carrier E)ˣ),
    β = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν →
    algebraMap F.canonicalTopologicalData.Integers (subfieldIntegers F.Carrier E) π =
      (c : subfieldIntegers F.Carrier E) * ϖ ^ e →
    β ^ (e : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) = subfieldIntegerUnits E a →
    Algebra.adjoin F.canonicalTopologicalData.Integers
      {residue (subfieldIntegers F.Carrier E) (a : subfieldIntegers F.Carrier E)} = ⊤ →
    Int.gcd ν (e : ℤ) = 1 → Nat.Coprime p e →
    ∀ (g : GeneralLinear (r + 1) F.canonicalTopologicalData.Integers),
    (∀ i j : Fin (r + 1), j < i → g.val i j ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
    (∀ i, g.val i i - 1 ∈ maximalIdeal F.canonicalTopologicalData.Integers) →
    let g₀ := Matrix.GeneralLinearGroup.toLin
      (Matrix.GeneralLinearGroup.map F.canonicalTopologicalData.Integers.subtype g)
    let B := subfieldUnits F.Carrier E (Fin (r + 1) → F.Carrier)
    Commute (B β) g₀ → CriticalDerived.Shifts L d (B β * g₀) →
    d * (e : ℤ) = (L.period : ℤ) * ν → ∀ x : Eˣ, B x ∈ L.stabilizer

theorem cyclicInductionCuspidalSupport : CyclicInductionCuspidalSupportStatement.{u, v} := by
  intro p _ F r E _ _ _ _ _ L π hπ ϖ hϖ β e ν d b c a hβ hRel ha hRes hCop hTame g hLower hDiagonal
  dsimp only
  intro hComm hShift hRelation
  exact subfield_normalizes_of_cuspidal_mul_positiveIwahori F E L hπ hϖ β e ν d b c a
    hβ hRel ha hRes hCop hTame g hLower hDiagonal hComm hShift hRelation

end Langlands.BaseChange
