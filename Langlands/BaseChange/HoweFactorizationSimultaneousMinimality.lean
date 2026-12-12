import Langlands.BaseChange.HoweFactorizationUnramifiedMinimality
import Langlands.BaseChange.PadicSubfieldNormalization

/-! # Simultaneous tame Howe factorizations over an unramified base -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IntermediateField IsLocalRing PadicField.TopologicalData ValuativeRel
open TameHoweFactorization Langlands.Unramified
open scoped IntermediateField

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  (K : PadicField.{w} p)

local notation "B" => F.Carrier
local notation "L" => E.Carrier
local notation "A" => K.Carrier
local notation "S" => subfieldIntegers B A
local notation "R" => subfieldIntegers L A

/-- In a tame tower with unramified first step, a single Howe factorization
has minimal factors over both bases, with the same relative ramification
index and normalized order in the corresponding simple extensions. -/
def HoweFactorizationSimultaneousMinimalityStatement : Prop :=
  ∀ [Algebra B L] [IsScalarTower (Padic p) B L]
    [Algebra B A] [IsScalarTower (Padic p) B A]
    [Algebra L A] [IsScalarTower (Padic p) L A] [IsScalarTower B L A]
    [FiniteDimensional B L] [FiniteDimensional B A] [FiniteDimensional L A],
    F.canonicalTopologicalData.ramificationIndex = E.canonicalTopologicalData.ramificationIndex →
    IsUnit ((subfieldRamificationIndex B A : ℕ) : 𝒪[B]) → ∀ γ : Aˣ,
    ∃ (δ : Aˣ) (y : Sˣ) (y' : Rˣ),
      γ = δ * subfieldIntegerUnits A y ∧
      subfieldIntegerUnits A y = subfieldIntegerUnits A y' ∧
      (y : S) - 1 ∈ subfieldMaximalIdeal B A ∧
      (y' : R) - 1 ∈ subfieldMaximalIdeal L A ∧
      (∃ (N : ℕ) (c : B), IsUnit (N : 𝒪[B]) ∧ (δ : A) ^ N = algebraMap B A c) ∧
      let D := B⟮(δ : A)⟯
      let M := L⟮(δ : A)⟯
      let δ₀ := AdjoinSimple.gen B (δ : A)
      let δ₁ := AdjoinSimple.gen L (δ : A)
      IsMinimalOver B D δ₀ ∧ IsMinimalOver L M δ₁ ∧
      subfieldRamificationIndex B D = subfieldRamificationIndex L M ∧
      subfieldNormalizedValuation B D δ₀ = subfieldNormalizedValuation L M δ₁

set_option maxHeartbeats 1500000 in
theorem howeFactorizationSimultaneousMinimality :
    HoweFactorizationSimultaneousMinimalityStatement.{u,v,w} F E K := by
  intro _ _ _ _ _ _ _ _ _ _ hram htame γ
  obtain ⟨δ, γ', hγ, ⟨z, hz, hz₁⟩, π, n, a, ζ, N,
      hπ, hn, hcop, hnunit, hN, hζ, hδ, hmin, he, hv⟩ :=
    exists_howeFactorization_rootOfUnity htame γ
  have : IsDiscreteValuationRing S := subfieldIntegers_isDiscreteValuationRing B A
  have : IsDiscreteValuationRing R := subfieldIntegers_isDiscreteValuationRing L A
  rw [subfieldMaximalIdeal_eq] at hz₁
  have hzu : IsUnit z := Langlands.Geometry.Building.isUnit_of_sub_one_mem_maximalIdeal hz₁
  let e : S ≃+* R := (padicSubfieldIntegerEquiv F K).trans (padicSubfieldIntegerEquiv E K).symm
  let y : Sˣ := hzu.unit
  let y' : Rˣ := Units.map e.toMonoidHom y
  have hy : subfieldIntegerUnits A y = γ' := Units.ext (by
    change ((y : S) : A) = (γ' : A)
    simpa only [y, hzu.unit_spec] using hz)
  have hyy' : subfieldIntegerUnits A y = subfieldIntegerUnits A y' := Units.ext (by
    change ((y : S) : A) = ((e (y : S)) : A)
    rfl)
  have hy₁ : (y : S) - 1 ∈ subfieldMaximalIdeal B A := by
    rwa [subfieldMaximalIdeal_eq, hzu.unit_spec]
  have hy'₁ : (y' : R) - 1 ∈ subfieldMaximalIdeal L A := by
    change e (y : S) - 1 ∈ subfieldMaximalIdeal L A
    rw [subfieldMaximalIdeal_eq, ← map_one e, ← map_sub, mem_maximalIdeal, mem_nonunits_iff]
    rw [← hzu.unit_spec, mem_maximalIdeal, mem_nonunits_iff] at hz₁
    exact fun h => hz₁ (by simpa only [RingEquiv.symm_apply_apply] using h.map e.symm)
  obtain ⟨hmin', he', hv'⟩ := howeFactorizationUnramifiedMinimality F E hram A hπ hN hζ hn hcop hδ
  refine ⟨δ, y, y', hγ.trans (congrArg (δ * ·) hy.symm), hyy', hy₁, hy'₁, ?_,
    hmin, hmin', he.trans he'.symm, hv.trans hv'.symm⟩
  refine ⟨n * N, ((π : B) ^ a) ^ N, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact hnunit.mul hN
  · rw [pow_mul, hδ, mul_pow, hζ, mul_one, map_pow, map_zpow₀]

end Langlands.BaseChange
