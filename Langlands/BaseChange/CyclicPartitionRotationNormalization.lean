import Langlands.BaseChange.CyclicSteinbergRotationNormalization

/-! # Rotation traces induced from column-normalized block intertwiners -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis JacquetLanglands
open RotationCosetTables CyclicRotationTableScaling CyclicSteinbergRotationTrace
open MinimalRepresentativeTables BushnellKutzko BushnellKutzko.SplitTypeJacquet
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

private theorem product_block_signs {s N r e : ℕ} (β : BlockShape s)
    (hN : e * (r * s) = N) (k : ℤ) :
    (∏ j, (-1 : ℂ) ^ (((r * (e * β.size j) : ℕ) : ℤ) * (k * β.size j) - k * β.size j)) =
      (-1 : ℂ) ^ ((N : ℤ) * k - k * s) := by
  have hsign (b : ℕ) :
      (-1 : ℂ) ^ (((r * (e * b) : ℕ) : ℤ) * (k * b) - k * b) =
        (-1 : ℂ) ^ (((r : ℤ) * e * k - k) * b) := by
    have hsplit : (((r * (e * b) : ℕ) : ℤ) * (k * b) - k * b) =
        ((r : ℤ) * e * k - k) * b + ((r : ℤ) * e * k) * ((b : ℤ) * ((b : ℤ) - 1)) := by
      push_cast
      ring
    rw [hsplit, zpow_add₀ (neg_ne_zero.mpr one_ne_zero),
      ((Int.even_mul_pred_self (b : ℤ)).mul_left _).neg_one_zpow, mul_one]
  have hsum : ∑ j, (β.size j : ℤ) = s := by exact_mod_cast β.sum_eq
  have hrank : (N : ℤ) = e * (r * s) := by exact_mod_cast hN.symm
  simp_rw [hsign]
  let a (j : Fin β.length) := ((r : ℤ) * e * k - k) * β.size j
  trans (-1 : ℂ) ^ ∑ j, a j
  · change (∏ j, (-1 : ℂ) ^ a j) = _
    induction Finset.univ (α := Fin β.length) using Finset.cons_induction with
    | empty => simp
    | cons j J hj ih => rw [Finset.prod_cons, Finset.sum_cons, zpow_add₀ (by norm_num), ih]
  · simp only [a, ← Finset.mul_sum, hsum, hrank]
    congr 1
    ring

open Classical in
/-- The signed binary table formula uses the induced operator of any family of
column-normalized block intertwiners. -/
def CyclicPartitionRotationNormalizationStatement [MeasurableSpace K] [BorelSpace K]
    {s m r e q : ℕ} (β : BlockShape s) (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (_hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] : Prop :=
  FML.ord K (ϖ : K) = 1 →
  μF.real (𝒪[K] : Set K) = 1 →
  μG (standardMaximalCompact K (m + 1)) = 1 →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  let βr := scaleShape β r (r * s) rfl hr
  let B := scaleShape βr e (m + 1) hN he
  let ζ := Circle.toUnits (κ ϖ)
  let R := blockSteinbergProduct.{u, v} F β he hr ζ
  ∀ (hR : ∀ j, IsAdmissible (R j)) (A : ∀ _j, Module.End ℂ _)
    (hA : ∀ j, IsKappaIntertwiner κ (R j) (A j)),
    (∀ j, ∀ x ∈ fixedVectors (R j) (J0 K (fun a : Fin (B.size j) => a.val / r)), A j x = x) →
    ∀ (α : BlockShape s) (k : ℤ), IsCoprime k (e : ℤ) →
      twistedDistribution μG (partitionSteinbergProduct.{u, v} F β hN hr he ζ)
        (isAdmissible_normalizedProductInduced B R hR) (inducedKappaIntertwiner B κ hκ R A hA)
        (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
          (k * (r * s : ℕ))) =
        ((Finset.univ.filter fun a : Tables α β => ∀ i j, a.1 i j ≤ 1).card : ℂ) *
          (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s)

open Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem cyclicPartitionRotationNormalization [MeasurableSpace K] [BorelSpace K]
    {s m r e q : ℕ} (β : BlockShape s) (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] :
    CyclicPartitionRotationNormalizationStatement.{u, v} F β hN hr he hπ hϖ hq κ hκ μF μG := by
  intro hord hμF hμG hker βr B ζ R hR A hA hfix α k hk
  have hκ₀ (a : Kˣ) (ha : valuation K (a : K) = 1) : κ a = 1 := by
    have ho : (T).ord (a : K) = 0 := (ord_eq_zero_iff_valuation_eq_one a).mpr ha
    exact (hker a).mpr (ho ▸ dvd_zero (r : ℤ))
  let μi (j : Fin β.length) := glHaar K (B.size j)
  have hμi (j : Fin β.length) : μi j (standardMaximalCompact K (B.size j)) = 1 :=
    glHaar_integralGL _ _
  let αr := scaleShape α r (r * s) rfl hr
  change twistedDistribution μG ((LocalFieldData.ofInstances K).normalizedProductInduced B R)
    (isAdmissible_normalizedProductInduced B R hR) (inducedKappaIntertwiner B κ hκ R A hA)
    (rotationCosetTest hπ (repeatShape αr e (m + 1) hN) (k * (r * s : ℕ))) = _
  rw [twistedDistribution_normalizedProductInduced_rotationCoset hπ αr βr hN hN he hk
    R hR κ hκ hκ₀ A hA μi hμi μG hμG]
  let w (j : Fin β.length) :=
    (-1 : ℂ) ^ (((r * (e * β.size j) : ℕ) : ℤ) * (k * β.size j) - k * β.size j)
  trans ∑ a : Tables αr βr, if ∀ i j, a.1 i j = 0 ∨ a.1 i j = r then ∏ j, w j else 0
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hcol (j : Fin β.length) :
        twistedDistribution (μi j) (R j) (hR j) (A j)
          (rotationCosetTest hπ (periodicShape αr βr a e j) (k * βr.size j)) =
        if ∀ i, a.1 i j = 0 ∨ a.1 i j = r then w j else 0 := by
      have ht := cyclicSteinbergRotationNormalization.{u, v} F
        (Nat.mul_left_comm e r (β.size j)) (Nat.mul_pos he (β.positive j)) hr
        hπ hϖ hq κ μF (μi j) (hR j) (A j) hord hμF (hμi j) hker (hA j) (hfix j)
        (e := e) (s := β.size j)
      rw [periodicShape_eq_repeat, ht rfl he (β.positive j) rfl _ k hk]
      simp only [genShape_size_eq_iff, w]
    calc
      _ = ∏ j : Fin β.length, (if ∀ i, a.1 i j = 0 ∨ a.1 i j = r then w j else 0) :=
        Finset.prod_congr rfl fun j _ => hcol j
      _ = _ := by
        rw [Fintype.prod_ite_zero]
        split
        · rename_i h
          rw [ite_eq_left (forall_comm.mp h)]
        · rename_i h
          rw [ite_eq_right (mt forall_comm.mpr h)]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    change ((_ : ℕ) : ℂ) * (∏ j, w j) = _
    rw [card_scaledBinaryTables α β hr, product_block_signs β hN]

end Langlands.BaseChange
