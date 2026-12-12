import Langlands.BaseChange.CyclicCompactGermAtRank
import Langlands.BaseChange.CyclicGermTraceSeparation
import Langlands.BaseChange.CyclicRotationSlopeTest

/-! # Uniqueness of normalized compact germ coefficients -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory RotationCosetTables
open PadicField.TopologicalData QuotientIntegration RepeatedBlockShape Unramified ValuativeRel
open BushnellKutzko BushnellKutzko.SplitTypeJacquet

universe u v w

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearMeasurable
  heckeGeneralLinearBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 1300000 in
/-- The orbital value of the rotation test recovers the signed shape pairing. -/
theorem cyclicCompactGermExpansion_rotation_value
    {m s r b : ℕ} (hN : b * (r * s) = m + 1) (hr : 0 < r) (hb : 0 < b)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle)
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (γ : GeneralLinear (m + 1) K) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (a : ℤ) (c : Kˣ) (hc : (T).ord (c : K) = -a) (germs : s.Partition → ℂ)
    (hexp : IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ γ ν a c germs)
    (α : BlockShape s) :
    kappaOrbitalIntegral κ γ ν
        (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) b (m + 1) hN)
          (a * (r * s : ℕ))) =
      (-1 : ℂ) ^ ((m + 1 : ℕ) * a - a * s) * howeGermShapePairing germs α := by
  obtain ⟨hP, A, _, htable, hOrb⟩ := hexp
  have hTest := @cyclicRotationSlopeTest K _ (T).valuativeRel (T).topology (T).localField
  obtain ⟨hI, hcut⟩ := hTest hπ (ord_coe_of_irreducible F hπ)
    (scaleShape α r (r * s) rfl hr) hN a c hc
  have h := hOrb _ hI
  rw [hcut] at h
  exact h.trans (htable germs α)

/-- Two normalized expansions at the same point and slope with the same
quotient measure have equal coefficients, with independent representation universes. -/
def CyclicCompactGermUniquenessStatement : Prop :=
  ∀ {m s r b : ℕ} (hN : b * (r * s) = m + 1) (hr : 0 < r) (hb : 0 < b)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle)
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (μ' : Measure (GeneralLinear (m + 1) K)) [μ'.IsHaarMeasure]
    (γ : GeneralLinear (m + 1) K) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (a : ℤ) (c c' : Kˣ), (T).ord (c : K) = -a → (T).ord (c' : K) = -a →
    ∀ (germs germs' : s.Partition → ℂ),
      IsCyclicCompactGermExpansion.{u,v} F hN hr hb hπ κ μ γ ν a c germs →
      IsCyclicCompactGermExpansion.{u,w} F hN hr hb hπ κ μ' γ ν a c' germs' →
      germs = germs'

set_option maxHeartbeats 1500000 in
theorem cyclicCompactGermUniqueness : CyclicCompactGermUniquenessStatement.{u,v,w} F := by
  intro m s r b hN hr hb π hπ κ μ _ μ' _ γ ν a c c' hc hc' g g' hG hG'
  apply howeGermShapePairing_injective s
  funext α
  have h := cyclicCompactGermExpansion_rotation_value.{u,v} F hN hr hb hπ κ μ γ ν a c hc g hG α
  have h' := cyclicCompactGermExpansion_rotation_value.{u,w} F hN hr hb hπ κ μ' γ ν a c' hc' g' hG' α
  exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) (h.symm.trans h')

end Langlands.BaseChange
