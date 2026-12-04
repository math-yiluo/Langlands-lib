import Langlands.BaseChange.CyclicInductionIntegralOrderGeneration
import Langlands.BushnellKutzko.CriticalDerivedCyclicRows
import Langlands.BushnellKutzko.CorestrictionChains
import Langlands.BushnellKutzko.SubfieldValuationShifts

/-! # Field normalization of a lattice chain from a cuspidal shift -/

noncomputable section

namespace Langlands.BaseChange

open IsLocalRing IsDiscreteValuationRing Langlands.BushnellKutzko ValuativeRel

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
  (V : Type w) [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

local notation "O" => 𝒪[F]
local notation "S" => subfieldIntegers F E
local notation "M" => subfieldUnits F E V

omit [FiniteDimensional F E] in
private theorem subfieldUnits_baseIntegerUnit_shifts
    (L : LatticeChain O F V) {π : O} (hπ : Irreducible π) :
    CriticalDerived.Shifts L L.period (M (baseIntegerUnit E hπ.ne_zero)) := by
  have h := CriticalDerived.Shifts.of_stabilizer (L.uniformizerStabilizer hπ)
  rw [L.uniformizerStabilizer_shift hπ] at h
  have hEq : M (baseIntegerUnit E hπ.ne_zero) = (L.uniformizerStabilizer hπ).val := by
    apply Units.ext
    apply LinearMap.ext
    intro v
    rw [coe_subfieldUnits, subfieldEmbedding_apply, baseIntegerUnit_val,
      L.uniformizerStabilizer_apply, algebraMap_smul]
    rfl
  exact hEq.symm ▸ h

private theorem subfieldUnits_mem_stabilizer_of_generating_shifts
    (L : LatticeChain O F V) {ϖ a : S} (hϖ : Irreducible ϖ)
    (hGen : Algebra.adjoin O ({ϖ, a} : Set S) = ⊤)
    (t : ℤ) (ht : 0 ≤ t) (hϖShift : CriticalDerived.Shifts L t (M (subfieldIntegerUnit E hϖ.ne_zero)))
    (haOrder : subfieldEmbedding F E V (a : E) ∈ L.order) :
    ∀ x : Eˣ, M x ∈ L.stabilizer := by
  let f : S →ₐ[O] Module.End F V :=
    ((subfieldEmbedding F E V).restrictScalars O).comp (subfieldIntegers F E).val
  have hs : Algebra.adjoin O ({ϖ, a} : Set S) ≤ L.order.comap f := by
    apply Algebra.adjoin_le
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hxϖ | hx
    · rw [hxϖ]
      change subfieldEmbedding F E V (ϖ : E) ∈ L.order
      apply L.mem_order_iff_mem_endFiltration.mpr
      exact L.endFiltration_antitone ht hϖShift.1
    · rw [Set.mem_singleton_iff.mp hx]
      change subfieldEmbedding F E V (a : E) ∈ L.order
      exact haOrder
  have hAll (x : S) : subfieldEmbedding F E V (x : E) ∈ L.order := by
    rw [hGen] at hs
    exact hs (Algebra.mem_top : x ∈ (⊤ : Subalgebra O S))
  have hval (u : Sˣ) : ((M (subfieldIntegerUnits E u) : (Module.End F V)ˣ) : Module.End F V) =
      subfieldEmbedding F E V ((u : S) : E) := by
    rw [coe_subfieldUnits]
    rfl
  have hU (u : Sˣ) : CriticalDerived.Shifts L 0 (M (subfieldIntegerUnits E u)) := by
    refine ⟨?_, ?_⟩
    · rw [hval]
      exact L.mem_order_iff_mem_endFiltration.mp (hAll (u : S))
    · rw [← map_inv, ← map_inv, hval, neg_zero]
      exact L.mem_order_iff_mem_endFiltration.mp (hAll ((u⁻¹ : Sˣ) : S))
  intro x
  obtain ⟨k, u, rfl⟩ := subfieldUnit_factorization E hϖ x
  rw [map_mul, map_zpow]
  exact ((hU u).mul (hϖShift.zpow k)).mem_stabilizer

set_option maxHeartbeats 3200000 in
/-- Coprime shifts give a shifting extension uniformizer and a shift-zero residue generator.
As a result, every unit of the extension field stabilizes the chain. -/
theorem subfield_normalizes_of_coprime_shifts
    (L : LatticeChain O F V) {π : O} (hπ : Irreducible π) {ϖ : S} (hϖ : Irreducible ϖ)
    (β : Eˣ) (e : ℕ) (ν d : ℤ) (b c a : Sˣ)
    (hβ : β = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν)
    (hRel : algebraMap O S π = (c : S) * ϖ ^ e)
    (ha : β ^ (e : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) = subfieldIntegerUnits E a)
    (haRes : Algebra.adjoin O {residue S (a : S)} = ⊤)
    (hCop : Int.gcd ν (e : ℤ) = 1) (hShift : CriticalDerived.Shifts L d (M β))
    (hRelation : d * (e : ℤ) = (L.period : ℤ) * ν) :
    ∀ x : Eˣ, M x ∈ L.stabilizer := by
  let z := baseIntegerUnit E hπ.ne_zero
  let w := subfieldIntegerUnit E hϖ.ne_zero
  let f := subfieldIntegerUnits (F := F) E
  have hz : z = f c * w ^ (e : ℤ) := by
    apply Units.ext
    rw [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
    exact congrArg (fun x : S => (x : E)) hRel
  let i := Int.gcdA ν (e : ℤ)
  let j := Int.gcdB ν (e : ℤ)
  have hBez : ν * i + (e : ℤ) * j = 1 := by
    have h := Int.gcd_eq_gcd_ab ν (e : ℤ)
    rw [hCop, Nat.cast_one] at h
    exact h.symm
  let b' := b ^ i * c ^ j
  let ϖ' : S := (b' : S) * ϖ
  have hϖ' : Irreducible ϖ' :=
    (show Associated ϖ ϖ' from ⟨b', mul_comm ϖ (b' : S)⟩).irreducible hϖ
  have hUniformizer : β ^ i * z ^ j = subfieldIntegerUnit E hϖ'.ne_zero := by
    calc
      _ = (f b ^ i * w ^ (ν * i)) * (f c ^ j * w ^ ((e : ℤ) * j)) := by
        calc
          _ = (f b * w ^ ν) ^ i * (f c * w ^ (e : ℤ)) ^ j := congrArg₂ (· * ·)
            (congrArg (fun a : Eˣ => a ^ i) hβ) (congrArg (fun a : Eˣ => a ^ j) hz)
          _ = _ := by simp only [mul_zpow, ← zpow_mul]
      _ = f (b ^ i * c ^ j) * (w ^ (ν * i) * w ^ ((e : ℤ) * j)) := by
        rw [map_mul, map_zpow, map_zpow, mul_mul_mul_comm]
      _ = f (b ^ i * c ^ j) * w := by rw [← zpow_add, hBez, zpow_one]
      _ = _ := Units.ext (by
        rw [Units.val_mul, subfieldIntegerUnit_val, subfieldIntegerUnit_val]
        rfl)
  have hzShift : CriticalDerived.Shifts L L.period (M z) := subfieldUnits_baseIntegerUnit_shifts E V L hπ
  let t := i * d + j * (L.period : ℤ)
  have htEq : t * (e : ℤ) = L.period := by
    calc
      _ = i * (d * (e : ℤ)) + j * ((L.period : ℤ) * e) := by dsimp only [t]; ring
      _ = (L.period : ℤ) * (ν * i + (e : ℤ) * j) := by rw [hRelation]; ring
      _ = _ := by rw [hBez, mul_one]
  have ht : 0 ≤ t := by
    by_contra! h
    have hn := mul_nonpos_of_nonpos_of_nonneg h.le (Int.natCast_nonneg e)
    rw [htEq] at hn
    exact (not_le_of_gt (Int.natCast_pos.mpr L.period_pos)) hn
  have hϖShift : CriticalDerived.Shifts L t (M (subfieldIntegerUnit E hϖ'.ne_zero)) := by
    rw [← hUniformizer, map_mul, map_zpow, map_zpow]
    exact (hShift.zpow i).mul (hzShift.zpow j)
  have haShift : CriticalDerived.Shifts L 0 (M (f a)) := by
    have ht₀ : (e : ℤ) * d + (-ν) * (L.period : ℤ) = 0 := by
      rw [mul_comm (e : ℤ) d, hRelation]
      ring
    change CriticalDerived.Shifts L 0 (M (subfieldIntegerUnits E a))
    rw [← ha, map_mul, map_zpow, map_zpow, ← ht₀]
    exact (hShift.zpow (e : ℤ)).mul (hzShift.zpow (-ν))
  have hRel' : ϖ' ^ e = algebraMap O S π * ((c⁻¹ : Sˣ) : S) * (b' : S) ^ e := by
    have hc : (c : S) * ((c⁻¹ : Sˣ) : S) = 1 := c.val_inv
    dsimp only [ϖ']
    rw [hRel, mul_pow]
    calc
      _ = ((c : S) * ((c⁻¹ : Sˣ) : S)) * ϖ ^ e * (b' : S) ^ e := by rw [hc, one_mul, mul_comm]
      _ = _ := by ring
  have hGen : Algebra.adjoin O ({ϖ', (a : S)} : Set S) = ⊤ :=
    adjoin_uniformizer_residue_generator_eq_top (↥(𝒪[F])) (↥(subfieldIntegers F E)) ϖ' a
      hϖ'.maximalIdeal_eq.symm haRes
      π ((mem_maximalIdeal π).mpr hπ.not_isUnit) e (((c⁻¹ : Sˣ) : S) * (b' : S) ^ e)
      (by rw [← mul_assoc]; exact hRel')
  exact subfieldUnits_mem_stabilizer_of_generating_shifts E V L hϖ' hGen t ht hϖShift
    (L.mem_order_iff_mem_endFiltration.mpr haShift.1)

/-- A lattice chain shifted by a cuspidal scalar is normalized by its extension field. -/
def CyclicInductionTameLatticeNormalizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
    (V : Type w) [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (L : LatticeChain 𝒪[F] F V) (π : 𝒪[F]) (hπ : Irreducible π)
    (ϖ : subfieldIntegers F E) (hϖ : Irreducible ϖ)
    (β : Eˣ) (e : ℕ) (ν d : ℤ) (b c a : (subfieldIntegers F E)ˣ),
    β = subfieldIntegerUnits E b * subfieldIntegerUnit E hϖ.ne_zero ^ ν →
    algebraMap 𝒪[F] (subfieldIntegers F E) π = (c : subfieldIntegers F E) * ϖ ^ e →
    β ^ (e : ℤ) * baseIntegerUnit E hπ.ne_zero ^ (-ν) = subfieldIntegerUnits E a →
    Algebra.adjoin 𝒪[F] {residue (subfieldIntegers F E) (a : subfieldIntegers F E)} = ⊤ →
    Int.gcd ν (e : ℤ) = 1 → CriticalDerived.Shifts L d (subfieldUnits F E V β) →
    d * (e : ℤ) = (L.period : ℤ) * ν →
    ∀ x : Eˣ, subfieldUnits F E V x ∈ L.stabilizer

theorem cyclicInductionTameLatticeNormalization : CyclicInductionTameLatticeNormalizationStatement.{u, v, w} := by
  intro F _ _ _ _ E _ _ _ V _ _ _ _ L π hπ ϖ hϖ β e ν d b c a
  exact subfield_normalizes_of_coprime_shifts E V L hπ hϖ β e ν d b c a

end Langlands.BaseChange
