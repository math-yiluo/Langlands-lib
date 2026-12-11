import Langlands.BaseChange.CenteredCyclicSteinbergProperties
import Langlands.BaseChange.CompactSlopeDeterminantCutoff
import Langlands.BaseChange.KappaUniformizerParameter
import Langlands.BaseChange.TwistedCharacter.CharacterTwistHead

/-! # The rotation trace of a column-normalized cyclic Steinberg product -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear ValuativeRel MeasureTheory Unramified HarmonicAnalysis Hecke
open BushnellKutzko BushnellKutzko.SplitTypeJacquet JacquetLanglands
open RotationCosetTables CyclicRotationColumnTest CyclicSteinbergColumnTrace CyclicSteinbergRotationTrace
open CyclicCenteredSteinbergTrace
open CyclicSteinbergColumnTestAction CyclicSteinbergRectangularParameters
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open Conductor.OrderedUnramifiedProductComparison (data_ord)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)
local notation "ζ" => Circle.toUnits (κ ϖ)
local notation "W" => centeredSteinbergProductObj.{u, v} F h hn hr ζ
local notation "P" => centeredSteinbergProduct.{u, v} F h hn hr ζ

open Classical in
/-- The rotation trace table holds for any determinant-twist intertwiner
that fixes the column-parahoric invariants. -/
def CyclicSteinbergRotationNormalizationStatement [MeasurableSpace K] [BorelSpace K]
    {N n r q : ℕ} (h : N = r * n) (hn : 0 < n) (hr : 0 < r)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (_hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (_hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle)
    (μF : Measure K) [μF.IsAddHaarMeasure] (μG : Measure (GeneralLinear N K)) [μG.IsHaarMeasure]
    (hP : IsAdmissible P) (A : Module.End ℂ W) : Prop :=
  FML.ord K (ϖ : K) = 1 →
  μF.real (𝒪[K] : Set K) = 1 →
  μG (standardMaximalCompact K N) = 1 →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  IsKappaIntertwiner κ P A →
  (∀ x ∈ fixedVectors P (J0 K (fun a : Fin N => a.val / r)), A x = x) →
  ∀ {e s : ℕ}, n = e * s → 0 < e → 0 < s →
    ∀ (hN : e * (r * s) = N) (β : BlockShape (r * s)) (k : ℤ),
      IsCoprime k (e : ℤ) →
      twistedDistribution μG P hP A
        (rotationCosetTest hπ (repeatShape β e N hN) (k * (r * s : ℕ))) =
        if ∀ i, β.size i = r then (-1 : ℂ) ^ (((r * (e * s) : ℕ) : ℤ) * (k * s) - k * s)
        else 0

open Classical in
set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicSteinbergRotationNormalization [MeasurableSpace K] [BorelSpace K]
    {N n r q : ℕ} (h : N = r * n) (hn : 0 < n) (hr : 0 < r)
    {π : 𝒪[K]} (hπ : Irreducible π)
    (hϖ : Iwasawa.IsUniformizingElement (valuation K) ϖ)
    (hq : IsResidueCardinality (F := K) q) (κ : Kˣ →* Circle)
    (μF : Measure K) [μF.IsAddHaarMeasure] (μG : Measure (GeneralLinear N K)) [μG.IsHaarMeasure]
    (hP : IsAdmissible P) (A : Module.End ℂ W) :
    CyclicSteinbergRotationNormalizationStatement.{u, v} F h hn hr hπ hϖ hq κ μF μG hP A := by
  intro hord hμF hμG hker hA hfix e s hD he hs hN β k hk
  have hNpos : 0 < N := h.symm ▸ Nat.mul_pos hr hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  let ρ := inducedSteinberg.{u, v} F h ζ
  change IsKappaIntertwiner κ ρ A at hA
  have ho : (T).ord (ϖ : K) = 1 :=
    (data_ord (F := K) hϖ ϖ).trans (Conductor.UnramifiedPrincipalSeries.ord_uniformizer hϖ)
  have hζ : IsPrimitiveRoot (ζ : ℂ) r := (kappaUniformizerParameter F ϖ ho r hr κ hker).2.2.2
  have hκ₀ (a : Kˣ) (ha : valuation K (a : K) = 1) : κ a = 1 := by
    have ha' : (T).ord (a : K) = 0 := (ord_eq_zero_iff_valuation_eq_one a).mpr ha
    rw [hker, ha']
    exact dvd_zero _
  have hirr : ρ.IsIrreducible :=
    (centeredCyclicSteinbergProperties.{u, v} F h hn hr hπ hϖ hord hq κ hκ₀ hζ μF hμF).1
  obtain ⟨hρ₀, A₀, hA₀, hrotation⟩ := centered_twisted_rotation_trace_all.{u, v} F h hr
    hπ hϖ hord hq κ hκ₀ hζ μF hμF μG hμG
  obtain ⟨z, hz⟩ := exists_twistedDistribution_eq_smul_of_equiv_characterTwist μG
    ((Circle.toUnits.comp κ).comp determinant) hρ₀ hirr hP (Representation.Equiv.refl ρ)
    (hA₀.twistEquiv hirr) (hA.twistEquiv hirr)
  rw [IsKappaIntertwiner.twistEquiv_toLinearMap, IsKappaIntertwiner.twistEquiv_toLinearMap] at hz
  change twistedDistribution μG ρ hP A = z • twistedDistribution μG ρ hρ₀ A₀ at hz
  let α₁ := BlockShape.singletons (d + 1)
  let β₁ := scaleShape α₁ r (r * (d + 1)) rfl hr
  let h₁ : 1 * (r * (d + 1)) = m + 1 := (Nat.one_mul _).trans h.symm
  let f := rotationCosetTest hπ (repeatShape β₁ 1 (m + 1) h₁) (0 * (r * (d + 1) : ℕ))
  have hsize (i : Fin β₁.length) : β₁.size i = r := by
    change r * α₁.size i = r
    rw [BlockShape.singletons_size, Nat.mul_one]
  have hcop : IsCoprime (0 : ℤ) (1 : ℤ) := isCoprime_one_right
  let μ₁ := glHaar K (1 * (d + 1))
  have hmass₁ := glHaar_integralGL K (1 * (d + 1))
  have hf₀ : twistedDistribution μG ρ hρ₀ A₀ f = 1 := by
    have ht := hrotation (Nat.one_mul (d + 1)).symm Nat.one_pos hn h₁ μ₁ hmass₁ β₁ 0 hcop
    rw [ite_eq_left hsize] at ht
    simpa only [f, zero_mul, mul_zero, sub_zero, zpow_zero] using ht
  have hcol : (rotationParahoric hπ (columnShape h hr)).toSubgroup =
      J0 K (fun a : Fin (m + 1) => a.val / r) := by
    change J0 K (blkOf (columnShape h hr)) = _
    exact congrArg (J0 K) (funext fun a =>
      (blkOf_columnShape h hr a).trans (columnNumber_eq_div (finCongr h a)))
  have hfix' : ∀ x ∈ fixedVectors ρ (rotationParahoric hπ (columnShape h hr)).toSubgroup,
      A x = x := by
    rw [hcol]
    exact hfix
  have hbi := rotationCosetTest_mem_biInvariant_column hπ h hr β₁
    (fun i => by rw [hsize i]) h₁ 0
  have hf : twistedDistribution μG ρ hP A f = 1 := by
    rw [twistedDistribution_eq_of_fixed μG ρ hP A hfix' f hbi]
    have ht := centered_ordinary_rotation_trace.{u, v} F h (Nat.one_mul (d + 1)).symm
      Nat.one_pos hr hn h₁ hπ hϖ ζ hζ μ₁ hmass₁ μG hμG hP α₁ 0 hcop
    rw [ite_eq_left (show α₁ = BlockShape.singletons (d + 1) from rfl)] at ht
    simpa only [f, β₁, zero_mul, mul_zero, sub_zero, zpow_zero] using ht
  have hz1 : z = 1 := by
    have ht := congrArg (fun D : Distribution (GeneralLinear (m + 1) K) => D f) hz
    rw [LinearMap.smul_apply, hf, hf₀, smul_eq_mul, mul_one] at ht
    exact ht.symm
  rw [hz1, one_smul] at hz
  let μs := glHaar K (e * s)
  exact (congrArg (fun D : Distribution (GeneralLinear (m + 1) K) =>
    D (rotationCosetTest hπ (repeatShape β e (m + 1) hN) (k * (r * s : ℕ)))) hz).trans
      (hrotation hD he hs hN μs (glHaar_integralGL K (e * s)) β k hk)

end Langlands.BaseChange
