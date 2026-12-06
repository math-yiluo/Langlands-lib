import Langlands.BushnellKutzko.CorestrictionChains
import Langlands.BushnellKutzko.SubfieldValuationShifts

/-! # Principal units on the chain of fractional ideals -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IsDiscreteValuationRing ValuativeRel

universe u v

section Subfield

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {K : Type v} [Field K] [Algebra F K] [FiniteDimensional F K]

local notation "R" => subfieldIntegers F K
local notation "L" => subfieldBasisChain (F := F) (Module.Basis.singleton (Fin 1) K)

private theorem mem_singletonBasisChain_lattice {ϖ : R} (hϖ : Irreducible ϖ)
    {i : ℤ} {x : K} :
    x ∈ (L hϖ).lattice i ↔ ∃ z : R, (ϖ : K) ^ i * (z : K) = x := by
  have hrange : Set.range (Module.Basis.singleton (Fin 1) K) = ({1} : Set K) := by
    ext
    simp
  have hspan (w : K) : w ∈ Submodule.span R ({1} : Set K) ↔ ∃ z : R, (z : K) = w := by
    rw [Submodule.mem_span_singleton]
    simp [Algebra.smul_def]
  rw [subfieldBasisChain_lattice, Submodule.mem_smul_pointwise_iff_exists, hrange]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, rfl⟩ := (hspan w).mp hw
    exact ⟨z, rfl⟩
  · rintro ⟨z, rfl⟩
    exact ⟨(z : K), (hspan _).mpr ⟨z, rfl⟩, rfl⟩

/-- In the chain of fractional ideals, the zeroth lattice is the integer ring. -/
theorem singletonBasisChain_lattice_zero {ϖ : R} (hϖ : Irreducible ϖ) :
    (L hϖ).lattice 0 = (subfieldIntegers F K).toSubmodule := by
  ext x
  rw [mem_singletonBasisChain_lattice hϖ]
  simp only [zpow_zero, one_mul]
  exact ⟨fun ⟨z, hz⟩ => hz ▸ z.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩

end Subfield

/-- Multiplication by a principal unit lies in `U¹` of the chain of fractional ideals. -/
def SubfieldPrincipalUnitChainStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (K : Type v) [Field K] [Algebra F K] [FiniteDimensional F K]
    (ϖ : subfieldIntegers F K) (hϖ : Irreducible ϖ)
    (y : (subfieldIntegers F K)ˣ),
    (y : subfieldIntegers F K) - 1 ∈ subfieldMaximalIdeal F K →
      subfieldUnits F K K (subfieldIntegerUnits K y) ∈
        (subfieldBasisChain (F := F) (Module.Basis.singleton (Fin 1) K) hϖ).unitFiltration 1

/-- Proof of `SubfieldPrincipalUnitChainStatement`. -/
theorem subfieldPrincipalUnitChain : SubfieldPrincipalUnitChainStatement.{u, v} := by
  intro F _ _ _ _ K _ _ _ ϖ hϖ y hy
  let R := subfieldIntegers F K
  let L := subfieldBasisChain (F := F) (Module.Basis.singleton (Fin 1) K) hϖ
  have horder (a : Rˣ) : (subfieldUnits F K K (subfieldIntegerUnits K a) : Module.End F K) ∈
      L.order := by
    apply (L.mem_order).mpr
    intro i x hx
    obtain ⟨w, rfl⟩ := (mem_singletonBasisChain_lattice hϖ).mp hx
    apply (mem_singletonBasisChain_lattice hϖ).mpr
    refine ⟨(a : R) * w, ?_⟩
    change (ϖ : K) ^ i * (((a : R) * w : R) : K) =
      ((a : R) : K) * ((ϖ : K) ^ i * (w : K))
    rw [Subalgebra.coe_mul]
    exact mul_left_comm _ _ _
  apply (L.mem_unitFiltration).mpr
  refine ⟨horder y, ?_, ?_⟩
  · simpa only [map_inv] using horder y⁻¹
  rw [subfieldMaximalIdeal_eq F K, hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at hy
  obtain ⟨z, hz⟩ := hy
  have hδ : ((y : R) : K) - 1 = (ϖ : K) * (z : K) := by
    simpa only [Subalgebra.coe_sub, Subalgebra.coe_one, Subalgebra.coe_mul]
      using congrArg (fun w : R => (w : K)) hz
  have hact : (subfieldUnits F K K (subfieldIntegerUnits K y) : Module.End F K) - 1 =
      subfieldEmbedding F K K (((y : R) : K) - 1) := by
    rw [map_sub, map_one]
    rfl
  rw [hact]
  apply (L.mem_endFiltration).mpr
  intro i x hx
  obtain ⟨w, rfl⟩ := (mem_singletonBasisChain_lattice hϖ).mp hx
  apply (mem_singletonBasisChain_lattice hϖ).mpr
  refine ⟨z * w, ?_⟩
  change (ϖ : K) ^ (i + 1) * ((z * w : R) : K) =
    (((y : R) : K) - 1) * ((ϖ : K) ^ i * (w : K))
  rw [zpow_add_one₀ (fun h => hϖ.ne_zero (Subtype.ext h)), Subalgebra.coe_mul, hδ]
  ring

end Langlands.BaseChange
