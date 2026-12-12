import Langlands.BaseChange.CyclicSlopeOrbitalComparison

/-! # The compact germ comparison for a principal-unit shift -/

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
attribute [local instance] leftQuotient_borelSpace

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData

private theorem repeatShape_one_eq_scaleShape {s m r : ℕ}
    (hN : 1 * (r * s) = m) (hr : 0 < r) (C : BlockShape s) :
    repeatShape (scaleShape C r (r * s) rfl hr) 1 m hN =
      scaleShape C r m (by simpa only [one_mul] using hN) hr := by
  refine BlockShape.ext_of_size (one_mul _) fun i => ?_
  have hi : (i : ℕ) < C.length := by
    simpa only [repeatShape_length, one_mul, scaleShape] using i.isLt
  change r * C.size ⟨(i : ℕ) % C.length, _⟩ = r * C.size ⟨i, hi⟩
  exact congrArg (fun j => r * C.size j) (Fin.ext (Nat.mod_eq_of_lt hi))

set_option maxHeartbeats 1500000 in
/-- In the compact germ expansion at slope zero, the normalized parahoric
orbital value is the shape pairing of the germ coefficients. -/
theorem cyclicZeroRotationOrbital_pairing
    {m s r : ℕ} (hN : 1 * (r * s) = m + 1) (hr : 0 < r)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle)
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (γ : GeneralLinear (m + 1) K) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (germs : s.Partition → ℂ)
    (hexp : IsCyclicCompactGermExpansion.{u,v} F hN hr Nat.one_pos hπ κ μ γ ν 0 1 germs)
    (C : BlockShape s) :
    kappaOrbitalIntegral κ γ ν
      (rotationCosetTest hπ (scaleShape C r (m + 1) (by simpa only [one_mul] using hN) hr) 0) =
        howeGermShapePairing germs C := by
  classical
  obtain ⟨hP, A, _, htable, hOrb⟩ := hexp
  have hzero : (T).ord ((1 : Kˣ) : K) = -(0 : ℤ) := by
    simp only [Units.val_one, neg_zero, (T).ord_one]
  obtain ⟨hI, hcut⟩ := @cyclicRotationSlopeTest K _ (T).valuativeRel (T).topology
    (T).localField m (r * s) 1 π hπ (ord_coe_of_irreducible F hπ)
    (scaleShape C r (r * s) rfl hr) hN 0 1 hzero
  have h := hOrb _ hI
  rw [hcut] at h
  simpa only [mul_zero, zero_mul, sub_zero, zpow_zero, one_mul, repeatShape_one_eq_scaleShape]
    using h.trans (htable germs C)

variable (E : PadicField.{v} p)

local notation "L" => E.Carrier
local notation "U" => E.canonicalTopologicalData

open Classical in
/-- The shift from a prescribed determinant slice to a principal
unit compares the slope-zero germs by the reciprocal of the slice scale. -/
def CyclicPrincipalShiftGermsStatement : Prop :=
  ∀ [MeasurableSpace K] [BorelSpace K] [MeasurableSpace L] [BorelSpace L]
    {s m n r e : ℕ} (hF : e * (r * s) = m + 1) (hE : e * (1 * s) = n + 1)
    (hr : 0 < r) (he : 0 < e),
    (U).residueCardinality = (T).residueCardinality ^ r →
    ∀ {π : 𝒪[K]} (hπ : Irreducible π) {π' : 𝒪[L]} (hπ' : Irreducible π')
      (κ : Kˣ →* Circle), Continuous κ →
      (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
      ∀ (μF : Measure K) [μF.IsAddHaarMeasure] (μE : Measure L) [μE.IsAddHaarMeasure],
        μF.real (𝒪[K] : Set K) = 1 → μE.real (𝒪[L] : Set L) = 1 →
        ∀ (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
          (μ' : Measure (GeneralLinear (n + 1) L)) [μ'.IsHaarMeasure],
          μ (standardMaximalCompact K (m + 1)) = 1 →
          μ' (standardMaximalCompact L (n + 1)) = 1 →
          let h : r * (n + 1) = m + 1 := by rw [← hE, one_mul, Nat.mul_left_comm, hF]
          ∀ (η : K) (η' : L),
            valuation K (η - 1) < 1 → valuation L (η' - 1) < 1 →
            ∀ (γ x : GeneralLinear (m + 1) K) (γ' x' : GeneralLinear (n + 1) L),
              γ.val = η • (1 + x.val) → γ'.val = η' • (1 + x'.val) →
              valuation K γ.val.det = 1 → valuation L γ'.val.det = 1 →
              ∀ (ν : Measure (LeftQuotient (glCentralizer γ)))
                (ν' : Measure (LeftQuotient (glCentralizer γ')))
                (hx : glCentralizer γ = glCentralizer x) (hx' : glCentralizer γ' = glCentralizer x'),
                ∀ (k : ℕ), IsCoprime (k : ℤ) (e : ℤ) →
                  ∀ (c : Kˣ) (c' : Lˣ),
                    (T).ord (c : K) = -(k : ℤ) → (U).ord (c' : L) = -(k : ℤ) →
                    (T).ord (determinant x : K) = ((k * (r * s) : ℕ) : ℤ) →
                    (U).ord (determinant x' : L) = ((k * s : ℕ) : ℤ) →
                    ∀ (g g' : (n + 1).Partition → ℂ) (gx gx' : s.Partition → ℂ)
                      (D D' : ℂ),
                      IsCyclicCompactGermExpansion.{u,v} F
                        (by simpa only [one_mul] using h : 1 * (r * (n + 1)) = m + 1)
                        hr Nat.one_pos hπ κ μ γ ν 0 1 g →
                      IsCyclicCompactGermExpansion.{v,u} E
                        (by simp : 1 * (1 * (n + 1)) = n + 1)
                        Nat.one_pos Nat.one_pos hπ' 1 μ' γ' ν' 0 1 g' →
                      IsCyclicCompactGermExpansion.{u,v} F hF hr he hπ κ μ x
                        (ν.map (leftQuotientEquivOfEq hx)) k c gx →
                      IsCyclicCompactGermExpansion.{v,u} E hE Nat.one_pos he hπ' 1 μ' x'
                        (ν'.map (leftQuotientEquivOfEq hx')) k c' gx' →
                      D * cyclicInducedSlopeScalingFactor (m + 1) (n + 1)
                        (T).residueCardinality (k * (r * s)) = D' →
                      D' ≠ 0 → (∀ β, D' * gx β = gx' β) → ∀ β, D * g β = g' β

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicPrincipalShiftGerms : CyclicPrincipalShiftGermsStatement.{u,v} F E := by
  classical
  intro _ _ _ _ s m n r e hF hE hr he hq π hπ π' hπ' κ hκ hker μF _ μE _ hμF hμE
    μ _ μ' _ hμ hμ' h η η' hη hη' γ x γ' x' hγ hγ' hdet hdet' ν ν' hx hx'
    k hk c c' hc hc' ha ha' g g' gx gx' D D' hG hG' hX hX' hD hD' hcmp
  have hF0 : 1 * (r * (n + 1)) = m + 1 := by simpa only [one_mul] using h
  have hE0 : 1 * (1 * (n + 1)) = n + 1 := by simp
  obtain ⟨_, hshift⟩ := parahoricOrderSliceOrbitalShift hπ η hη γ x hγ hdet
  obtain ⟨_, hshift'⟩ := parahoricOrderSliceOrbitalShift hπ' η' hη' γ' x' hγ' hdet'
  have hcmp' (β : s.Partition) : gx β = D'⁻¹ * gx' β := by
    rw [← hcmp β, inv_mul_cancel_left₀ hD']
  have horb := cyclicSlopeOrbitalComparison.{u,v} F E hF hE hr he hq hπ hπ' κ hκ hker
    μF μE hμF hμE μ μ' hμ hμ' x (ν.map (leftQuotientEquivOfEq hx))
    x' (ν'.map (leftQuotientEquivOfEq hx')) k hk c (determinant x) c' (determinant x')
    hc hc' ha ha' gx gx' D'⁻¹ hX hX' hcmp'
  have hEq : (fun β => D * g β) = g' := by
    apply howeGermShapePairing_injective (n + 1)
    funext C
    let C₁ := scaleShape C r (m + 1) h hr
    have hC : scaleShape C 1 (n + 1) (one_mul _) Nat.one_pos = C := by
      exact BlockShape.ext_of_size rfl fun i => one_mul (C.size i)
    have hP := cyclicZeroRotationOrbital_pairing.{u,v} F hF0 hr hπ κ μ γ ν g hG C
    have hP' := cyclicZeroRotationOrbital_pairing.{v,u} E hE0 Nat.one_pos hπ'
      (1 : Lˣ →* Circle) μ' γ' ν' g' hG' C
    rw [hC] at hP'
    have hOrbit := horb C
    change kappaOrbitalIntegral κ x (ν.map (leftQuotientEquivOfEq hx))
      (parahoricOrderSliceTest C₁ (determinant x)) = _ at hOrbit
    rw [hshift κ ν C₁, hshift' (1 : Lˣ →* Circle) ν' C, hP, hP'] at hOrbit
    have hfactor :
        D * (D'⁻¹ * cyclicInducedSlopeScalingFactor (m + 1) (n + 1)
          (T).residueCardinality (k * (r * s))) = 1 := by
      rw [mul_left_comm D, hD, inv_mul_cancel₀ hD']
    calc
      howeGermShapePairing (fun β => D * g β) C = D * howeGermShapePairing g C := by
        simp only [howeGermShapePairing, Finset.mul_sum, mul_assoc]
      _ = howeGermShapePairing g' C := by rw [hOrbit, ← mul_assoc D, hfactor, one_mul]
  exact congrFun hEq

end Langlands.BaseChange
