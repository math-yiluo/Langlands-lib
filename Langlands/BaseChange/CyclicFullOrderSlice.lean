import Langlands.BaseChange.CyclicPrincipalShiftGerms
import Langlands.Group.GL.SingleBlock

/-! # The full order slice at integral slope and maximal twisting degree -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData QuotientIntegration RotationCosetTables Unramified
open BushnellKutzko RepeatedBlockShape

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData

private theorem shape_one (C : BlockShape 1) : C = BlockShape.singletons 1 := by
  have h : C.length = 1 := le_antisymm C.length_le (length_pos C)
  exact BlockShape.ext_of_size h fun i => C.singleBlock_size h i

/-- The parahoric shape with a single block in positive rank. -/
abbrev cyclicFullShape (m : ℕ) :=
  scaleShape (BlockShape.singletons 1) (m + 1) (m + 1) (mul_one _) (Nat.succ_pos m)

set_option maxHeartbeats 2000000 in
/-- At maximal twisting degree the signed full rotation value recovers the only shape pairing. -/
theorem cyclicFullRotationOrbital_pairing {m : ℕ} {π : 𝒪[K]} (hπ : Irreducible π)
    (κ : Kˣ →* Circle) (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (γ : GeneralLinear (m + 1) K) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (a : ℤ) (c : Kˣ) (hc : (T).ord (c : K) = -a) (germs : Nat.Partition 1 → ℂ)
    (hexp : IsCyclicCompactGermExpansion.{u,v} F
      (show 1 * ((m + 1) * 1) = m + 1 by simp) (Nat.succ_pos m) Nat.one_pos hπ κ μ γ ν a c germs)
    (C : BlockShape 1) :
    kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ (cyclicFullShape m) (a * (m + 1 : ℕ))) =
      (-1 : ℂ) ^ ((m : ℤ) * a) * howeGermShapePairing germs C := by
  classical
  obtain ⟨hP, A, _, htable, hOrb⟩ := hexp
  have hN : 1 * ((m + 1) * 1) = m + 1 := by simp
  let B := scaleShape C (m + 1) ((m + 1) * 1) rfl (Nat.succ_pos m)
  have he : repeatShape B 1 (m + 1) hN = cyclicFullShape m := by
    unfold B
    rw [shape_one C]
    refine BlockShape.ext_of_size (by rfl) fun i => ?_
    rfl
  obtain ⟨hI, hcut⟩ := @cyclicRotationSlopeTest K _ (T).valuativeRel (T).topology
    (T).localField m ((m + 1) * 1) 1 π hπ (ord_coe_of_irreducible F hπ) B hN a c hc
  have h := hOrb _ hI
  rw [hcut] at h
  have h' := h.trans (htable germs C)
  rw [he, mul_one, show ((m + 1 : ℕ) : ℤ) * a - a * (↑(1 : ℕ) : ℤ) = m * a by push_cast; ring] at h'
  exact h'

variable (E : PadicField.{v} p)
local notation "L" => E.Carrier
local notation "U" => E.canonicalTopologicalData

/-- With a nonzero rank-one reference value, the determinant slice in the maximal
order equals the full rotation orbital integral times the signed residue power. -/
def CyclicFullOrderSlice : Prop :=
  ∀ [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]
    (m : ℕ), (U).residueCardinality = (T).residueCardinality ^ (m + 1) →
    ∀ {π : 𝒪[K]} (hπ : Irreducible π) {π' : 𝒪[L]} (hπ' : Irreducible π')
      (κ : Kˣ →* Circle), Continuous κ →
      (∀ a, κ a = 1 ↔ ((m + 1 : ℕ) : ℤ) ∣ (T).ord (a : K)) →
      ∀ (μF : Measure K) [μF.IsAddHaarMeasure] (μE : Measure L) [μE.IsAddHaarMeasure],
        μF.real (𝒪[K] : Set K) = 1 → μE.real (𝒪[L] : Set L) = 1 →
        ∀ (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
          (μ' : Measure (GeneralLinear 1 L)) [μ'.IsHaarMeasure],
          μ (standardMaximalCompact K (m + 1)) = 1 → μ' (standardMaximalCompact L 1) = 1 →
          ∀ (γ : GeneralLinear (m + 1) K) (ν : Measure (LeftQuotient (glCentralizer γ)))
            (γ' : GeneralLinear 1 L) (ν' : Measure (LeftQuotient (glCentralizer γ')))
            (k : ℕ) (c a : Kˣ) (c' a' : Lˣ),
            (T).ord (c : K) = -(k : ℤ) → (U).ord (c' : L) = -(k : ℤ) →
            (T).ord (a : K) = ((k * (m + 1) : ℕ) : ℤ) → (U).ord (a' : L) = (k : ℤ) →
            ∀ (germs germs' : Nat.Partition 1 → ℂ),
              IsCyclicCompactGermExpansion.{u,v} F (show 1 * ((m + 1) * 1) = m + 1 by simp)
                (Nat.succ_pos m) Nat.one_pos hπ κ μ γ ν k c germs →
              IsCyclicCompactGermExpansion.{v,u} E (show 1 * (1 * 1) = 1 by simp)
                Nat.one_pos Nat.one_pos hπ' 1 μ' γ' ν' k c' germs' →
              ∀ t : ℂ, t ≠ 0 →
                kappaOrbitalIntegral 1 γ' ν' (rotationCosetTest hπ' (cyclicFullShape 0) k) = t →
                kappaOrbitalIntegral 1 γ' ν' (parahoricOrderSliceTest (BlockShape.singletons 1) a') = t →
                kappaOrbitalIntegral κ γ ν (parahoricOrderSliceTest (cyclicFullShape m) a) =
                  (-1 : ℂ) ^ ((m : ℤ) * k) *
                  cyclicInducedSlopeScalingFactor (m + 1) 1 (T).residueCardinality (k * (m + 1)) *
                  kappaOrbitalIntegral κ γ ν
                    (rotationCosetTest hπ (cyclicFullShape m) ((k : ℤ) * (m + 1 : ℕ)))

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicFullOrderSlice : CyclicFullOrderSlice.{u,v} F E := by
  classical
  intro _ _ _ _ m hq π hπ π' hπ' κ hκ hker μF _ μE _ hμF hμE μ _ μ' _ hμ hμ' γ ν γ' ν'
    k c a c' a' hc hc' ha ha' germs germs' hG hG' t ht hrot hslice
  let I := kappaOrbitalIntegral κ γ ν (rotationCosetTest hπ (cyclicFullShape m)
    ((k : ℤ) * (m + 1 : ℕ)))
  let σ : ℂ := (-1 : ℂ) ^ ((m : ℤ) * k)
  have hσ : σ * σ = 1 := by
    rw [show σ * σ = σ ^ 2 by rw [pow_two], show σ = (-1 : ℂ) ^ ((m : ℤ) * k) from rfl, ← zpow_natCast,
      ← zpow_mul, mul_comm, zpow_mul]
    norm_num
  let z := σ * I / t
  have hzg : germs = fun β => z * germs' β := by
    apply howeGermShapePairing_injective 1
    funext C
    have H : I = σ * howeGermShapePairing germs C :=
      cyclicFullRotationOrbital_pairing.{u,v} F hπ κ μ γ ν k c hc germs hG C
    have H' := cyclicFullRotationOrbital_pairing.{v,u} E hπ' 1 μ' γ' ν' k c' hc' germs' hG' C
    have he : t = howeGermShapePairing germs' C := by simpa [hrot] using H'
    calc
      howeGermShapePairing germs C = z * t := by
        rw [show z = σ * I / t from rfl, div_mul_cancel₀ _ ht, H, ← mul_assoc, hσ, one_mul]
      _ = howeGermShapePairing (fun β => z * germs' β) C := by
        rw [he, howeGermShapePairing, howeGermShapePairing, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  have H := cyclicSlopeOrbitalComparison.{u,v} F E (show 1 * ((m + 1) * 1) = m + 1 by simp)
    (show 1 * (1 * 1) = 0 + 1 by simp) (Nat.succ_pos m) Nat.one_pos hq hπ hπ' κ hκ hker
    μF μE hμF hμE μ μ' hμ hμ' γ ν γ' ν' k (by rw [Nat.cast_one]; exact isCoprime_one_right) c a c' a' hc hc' (by simpa using ha)
    (by simpa using ha') germs germs' z hG hG' (congrFun hzg) (BlockShape.singletons 1)
  rw [hslice] at H
  refine H.trans ?_
  rw [mul_one, mul_right_comm, show z = σ * I / t from rfl, div_mul_cancel₀ _ ht]
  exact mul_right_comm _ _ _

end Langlands.BaseChange
