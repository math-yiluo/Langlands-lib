import Langlands.BushnellKutzko.LatticeFullness
import Langlands.BushnellKutzko.HeisenbergCharacterLocalData
import Langlands.BushnellKutzko.LevelAttainingStratum
import Langlands.BushnellKutzko.NormalizerProof
import Langlands.BushnellKutzko.UnitFiltrationCharacterExtension
import Langlands.BushnellKutzko.CharacterCommutatorDepth

/-! # Comparison and finite indices of lattice-chain unit groups -/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type uV} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- `U¹(𝔄)` has finite index in `U(𝔄)` by reduction modulo the radical. -/
theorem LatticeChain.unitFiltration_one_finiteIndex_in_zero (L : LatticeChain 𝒪[F] F V) :
    ((L.unitFiltration 1).subgroupOf (L.unitFiltration 0)).FiniteIndex := by
  classical
  let P₀ := L.endFiltration 0
  let P₁ := (L.endFiltration 1).comap P₀.subtype
  let U₀ := L.unitFiltration 0
  let U₁ := (L.unitFiltration 1).subgroupOf U₀
  have : Finite (P₀ ⧸ P₁) := L.finite_endFiltration_quotient 0 1 (by decide)
  let reduction : U₀ → P₀ ⧸ P₁ := fun g =>
    Submodule.Quotient.mk ⟨((g : G) : A), L.mem_order_iff_mem_endFiltration.mp g.2.1⟩
  have hreduces (g h : U₀) : reduction g = reduction h ↔ g⁻¹ * h ∈ U₁ := by
    change Submodule.Quotient.mk _ = (Submodule.Quotient.mk _ : P₀ ⧸ P₁) ↔ _
    rw [Submodule.Quotient.eq]
    change ((g : G) : A) - ((h : G) : A) ∈ L.endFiltration 1 ↔ _
    have hginv := L.mem_order_iff_mem_endFiltration.mp (g⁻¹).2.1
    have hg := L.mem_order_iff_mem_endFiltration.mp g.2.1
    constructor
    · intro hmem
      change (((g⁻¹ * h : U₀) : G)) ∈ L.unitFiltration 1
      apply (L.mem_unitFiltration_of_sub_one_iff le_rfl).mpr
      have he : (((g⁻¹ * h : U₀) : G) : A) - 1 =
          (((g⁻¹ : U₀) : G) : A) * -(((g : G) : A) - ((h : G) : A)) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_neg, mul_sub,
          Units.inv_mul]
        abel
      rw [he, Nat.cast_one]
      simpa only [zero_add] using L.mul_mem_endFiltration hginv (neg_mem hmem)
    · intro hmem
      change ((g⁻¹ * h : U₀) : G) ∈ L.unitFiltration 1 at hmem
      have he : ((g : G) : A) - ((h : G) : A) =
          -(((g : G) : A) * ((((g⁻¹ * h : U₀) : G) : A) - 1)) := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul, mul_sub, ← mul_assoc,
          Units.mul_inv, one_mul, mul_one]
        abel
      rw [he]
      exact neg_mem (by simpa only [Nat.cast_one, zero_add] using L.mul_mem_endFiltration hg hmem.2.2)
  let quotientReduction : U₀ ⧸ U₁ → P₀ ⧸ P₁ :=
    Quotient.lift reduction fun g h hrel => (hreduces g h).mpr (QuotientGroup.leftRel_apply.mp hrel)
  have hinj : Function.Injective quotientReduction := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with | H g => ?_
    induction y using QuotientGroup.induction_on with | H h => ?_
    exact QuotientGroup.eq.mpr ((hreduces g h).mp hxy)
  have : Finite (U₀ ⧸ U₁) := Finite.of_injective quotientReduction hinj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- Every positive-depth unit group has finite index in `U¹(𝔄)`. -/
theorem LatticeChain.unitFiltration_relIndex_one_ne_zero (L : LatticeChain 𝒪[F] F V) {m : ℕ}
    (hm : 1 ≤ m) : (L.unitFiltration m).relIndex (L.unitFiltration 1) ≠ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact (L.unitFiltration_finiteIndex_in_one k).index_ne_zero

/-- Deep unit groups have finite relative index in every subgroup of the units of the order. -/
theorem LatticeChain.unitFiltration_relIndex_ne_zero_of_le_zero (L : LatticeChain 𝒪[F] F V)
    {m : ℕ} (hm : 1 ≤ m) {H : Subgroup G} (hH : H ≤ L.unitFiltration 0) :
    (L.unitFiltration m).relIndex H ≠ 0 := by
  have hmul := Subgroup.relIndex_mul_relIndex (L.unitFiltration m) (L.unitFiltration 1)
    (L.unitFiltration 0) (L.unitFiltration_antitone hm)
    (L.unitFiltration_antitone (Nat.zero_le 1))
  have h0 : (L.unitFiltration m).relIndex (L.unitFiltration 0) ≠ 0 := by
    rw [← hmul]
    exact mul_ne_zero (L.unitFiltration_relIndex_one_ne_zero hm)
      L.unitFiltration_one_finiteIndex_in_zero.index_ne_zero
  exact fun h => h0 (Subgroup.relIndex_eq_zero_of_le_right hH h)

/-- A deep unit group of one lattice chain lies in a given unit group of another. -/
theorem LatticeChain.exists_unitFiltration_le (L₁ L₂ : LatticeChain 𝒪[F] F V) {k : ℕ}
    (hk : 1 ≤ k) : ∃ m : ℕ, 1 ≤ m ∧ L₂.unitFiltration m ≤ L₁.unitFiltration k := by
  obtain ⟨m, hm, hle⟩ := L₂.exists_endFiltration_le_of_isFull (L₁.isFullSubmodule_endFiltration k)
  exact ⟨m, hm, LatticeChain.unitFiltration_le_of_endFiltration_le L₁ L₂ hk hle⟩

/-- The units of the order normalize every `U^k(𝔄)`. -/
theorem unitFiltration_zero_le_normalizer_unitFiltration (L : LatticeChain 𝒪[F] F V) (k : ℕ) :
    L.unitFiltration 0 ≤ Subgroup.normalizer (L.unitFiltration k : Set G) := by
  intro g hg
  have hnorm := normalizer F V L
  rw [hnorm.2.2.1 k]
  exact (hnorm.1 0).1 hg

end Langlands.BushnellKutzko
