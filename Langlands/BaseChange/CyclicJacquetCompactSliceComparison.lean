import Langlands.BaseChange.CenteredCyclicSteinbergProperties
import Langlands.BaseChange.CompactSlopeDeterminantCutoff
import Langlands.BaseChange.CyclicJacquetOrderSliceScaling
import Langlands.BaseChange.KappaLeviCharacterFiniteLength
import Langlands.Representation.Parabolic.IrreducibleOppositeJacquetFiniteLengthProof

/-! # Comparison of the compact order-slice traces on two fields -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.CyclicJacquetTableRefinement

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRectangularParameters
open Correspondence JacquetLanglands RankinSelberg RotationCosetTables TwistedVanDijk
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

section SingleField

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
  {π : 𝒪[F.Carrier]} (hπ : Irreducible π) {m n r : ℕ} (h : m + 1 = r * (n + 1))
  (hr : 0 < r) (κ : F.Carrierˣ →* Circle)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)
local notation "ρ" => inducedSteinberg.{u, v} F h (Circle.toUnits (κ ϖ))

set_option maxHeartbeats 5000000 in
private theorem cyclicSlice_irreducible (hr : 0 < r) (μF : Measure K) [μF.IsAddHaarMeasure]
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) :
    (ρ).IsIrreducible := by
  have ho : (T).ord (ϖ : K) = 1 := ord_coe_of_irreducible F hπ
  have hord : FML.ord K (ϖ : K) = 1 := by
    change FML.ord K (π : K) = 1
    rw [FML.ord_of_ne_zero K (coe_uniformizer_ne_zero hπ)]
    exact_mod_cast ho
  have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one (π := ϖ) hord
  have hq : IsResidueCardinality (F := K) (Nat.card (T).ResidueField) := rfl
  have hκ (a : Kˣ) (ha : valuation K (a : K) = 1) : κ a = 1 := by
    apply (hker a).mpr
    have ha' : (T).ord (a : K) = 0 := (ord_eq_zero_iff_valuation_eq_one a).mpr ha
    rw [ha']
    exact dvd_zero _
  have hprim := (kappaUniformizerParameter F ϖ ho r hr κ hker).2.2.2
  exact (centeredCyclicSteinbergProperties.{u, v} F h (Nat.succ_pos n) hr
    hπ hϖ (by exact_mod_cast hord) hq κ hκ hprim μF hμF).1

set_option maxHeartbeats 12000000 in
/-- The compact trace formula for the cyclic Steinberg induction with its
Jacquet admissibility, finite length and character densities supplied. -/
theorem cyclicJacquetCompactSlice_sum (μF : Measure K) [μF.IsAddHaarMeasure]
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρ A) (hρ : IsAdmissible ρ)
    (hκ : Continuous κ) (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (hμF : μF.real (𝒪[K] : Set K) = 1)
    (hμ : μ (standardMaximalCompact K (m + 1)) = 1)
    (hfix : ∀ x ∈ fixedVectors ρ (rotationParahoric hπ (columnShape h hr)).toSubgroup,
      A x = x)
    (C : BlockShape (m + 1)) (a : Kˣ) :
    twistedDistribution μ ρ hρ A
        (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m) (parahoricOrderSliceTest C a)) =
      cyclicOrderSliceSum C (T).residueCardinality (n + 1) r ((T).ord (a : K)) := by
  let : CharZero K := Algebra.charZero_of_charZero (Padic p) K
  let J (B : BlockShape (m + 1)) := (T).normalizedJacquet B ρ
  let hJ (B : BlockShape (m + 1)) : IsAdmissible (J B) :=
    FiniteLengthAssembly.isAdmissible_normalizedJacquet T B ρ hρ
  have hirr := cyclicSlice_irreducible.{u, v} F hπ h κ hr μF hμF hker
  have hfg := Parabolic.IrreducibleOppositeJacquetFiniteLength.finite_asModule_of_irreducible ρ hirr
  have hfin (B : BlockShape (m + 1)) :
      IsFiniteLength (_root_.MonoidAlgebra ℂ (B.Levi K)) (J B).asModule :=
    Parabolic.normalizedJacquetFiniteLength T B ρ hρ hfg
  have hD (B : BlockShape (m + 1)) : ∃ Θ : B.Levi K → ℂ,
      IsTwistedCharacterFunction (J B) (hJ B) (kappaNormalizedJacquetEnd B hA) Θ := by
    obtain ⟨Θ, hΘ, _⟩ := kappaLeviCharacterFiniteLength K (m + 1) (Nat.succ_pos m) B κ
      (J B) (hJ B) (hfin B) (kappaNormalizedJacquetEnd B hA)
      (kappaNormalizedJacquetEnd_covariance B hA ((T).leviModulus B))
    exact ⟨Θ, hΘ⟩
  choose Θ hΘ using hD
  exact cyclicJacquetCompactOrderSlice.{u, v} F hπ h hr κ μF A hA hρ μ hJ Θ
    hκ hker hμF hμ hfix hΘ hfin C a

end SingleField

section TwoFields

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] [MeasurableSpace E.Carrier] [BorelSpace E.Carrier]
  {πF : 𝒪[F.Carrier]} (hπF : Irreducible πF) {πE : 𝒪[E.Carrier]} (hπE : Irreducible πE)
  {m n r : ℕ} (h : m + 1 = r * (n + 1)) (hr : 0 < r) (κ : F.Carrierˣ →* Circle)

set_option hygiene false

local notation "K" => F.Carrier
local notation "L" => E.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "U" => E.canonicalTopologicalData
local notation "ϖF" => Units.mk0 (πF : K) (coe_uniformizer_ne_zero hπF)
local notation "ϖE" => Units.mk0 (πE : L) (coe_uniformizer_ne_zero hπE)
local notation "h₁" => (Nat.one_mul (n + 1)).symm
local notation "κ₁" => (1 : Lˣ →* Circle)
local notation "ρF" => inducedSteinberg.{u, v} F h (Circle.toUnits (κ ϖF))
local notation "ρE" => inducedSteinberg.{v, u} E h₁ (Circle.toUnits (κ₁ ϖE))

/-- On scaled shapes and orders the compact cyclic trace equals the ordinary
compact trace of the length-one model times the common residue power. -/
def CyclicJacquetCompactSliceComparisonStatement
    (μF : Measure K) [μF.IsAddHaarMeasure] (μE : Measure L) [μE.IsAddHaarMeasure]
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (ν : Measure (GeneralLinear (n + 1) L)) [ν.IsHaarMeasure]
    (A : Module.End ℂ _) (_hA : IsKappaIntertwiner κ ρF A)
    (hρF : IsAdmissible ρF) (hρE : IsAdmissible ρE) : Prop :=
  have := ‹BorelSpace E.Carrier›;
  have := ‹BorelSpace F.Carrier›;
  Continuous κ →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  (U).residueCardinality = (T).residueCardinality ^ r →
  μF.real (𝒪[K] : Set K) = 1 → μE.real (𝒪[L] : Set L) = 1 →
  μ (standardMaximalCompact K (m + 1)) = 1 → ν (standardMaximalCompact L (n + 1)) = 1 →
  (∀ x ∈ fixedVectors ρF (rotationParahoric hπF (columnShape h hr)).toSubgroup, A x = x) →
  ∀ (C : BlockShape (n + 1)) (k : ℕ) (a : Kˣ) (b : Lˣ),
    (T).ord (a : K) = ((r * k : ℕ) : ℤ) → (U).ord (b : L) = k →
    twistedDistribution μ ρF hρF A (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m)
      (parahoricOrderSliceTest (scaleShape C r (m + 1) h.symm hr) a)) =
      (((((T).residueCardinality : ℝ) ^
        ((((m + 1 : ℕ) : ℝ) - (n + 1 : ℕ)) / 2 * ((r * k : ℕ) : ℝ))) : ℝ) : ℂ) *
      Character.distribution ν ρE hρE
        (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen n) (parahoricOrderSliceTest C b))

set_option maxHeartbeats 12000000 in
theorem cyclicJacquetCompactSliceComparison
    (μF : Measure K) [μF.IsAddHaarMeasure] (μE : Measure L) [μE.IsAddHaarMeasure]
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (ν : Measure (GeneralLinear (n + 1) L)) [ν.IsHaarMeasure]
    (A : Module.End ℂ _) (hA : IsKappaIntertwiner κ ρF A)
    (hρF : IsAdmissible ρF) (hρE : IsAdmissible ρE) :
    CyclicJacquetCompactSliceComparisonStatement.{u, v} F E hπF hπE h hr κ μF μE μ ν A hA hρF hρE := by
  intro hκ hker hq hμF hμE hμ hν hfix C k a b ha hb
  have hker₁ (x : Lˣ) : κ₁ x = 1 ↔ (1 : ℤ) ∣ (U).ord (x : L) := by simp
  have hirr : (ρE).IsIrreducible :=
    cyclicSlice_irreducible.{v, u} E hπE h₁ κ₁ Nat.one_pos μE hμE hker₁
  let := CharacterSeparation.nontrivial_of_isIrreducible hirr
  have hId : IsKappaIntertwiner κ₁ ρE 1 := by
    refine ⟨one_ne_zero, fun g => ?_⟩
    simp only [MonoidHom.one_apply, Circle.coe_one, one_smul, Module.End.one_eq_id,
      LinearMap.comp_id, LinearMap.id_comp]
  have hUpper := cyclicJacquetCompactSlice_sum.{u, v} F hπF h hr κ μF μ A hA hρF
    hκ hker hμF hμ hfix (scaleShape C r (m + 1) h.symm hr) a
  have hLower := cyclicJacquetCompactSlice_sum.{v, u} E hπE h₁ Nat.one_pos κ₁ μE ν 1 hId hρE
    continuous_const hker₁ hμE hν (fun _ _ => rfl) C b
  rw [twistedDistribution_one, hb, hq] at hLower
  rw [hUpper, ha, hLower]
  exact cyclicOrderSliceScaling h.symm hr C (T).residueCardinality k
    (by exact_mod_cast Nat.zero_lt_one.trans (T).residueCardinality_gt_one)

end TwoFields

section FixedSlope

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

local notation "T" => LocalFieldData.ofInstances K

/-- On a test supported at the determinant order of the prescribed slope,
its fixed-slope cutoff and its single-slope cutoff agree. -/
theorem compactSlopeCutoff_parahoricOrderSliceTest {m e : ℕ} (he : 0 < e)
    (C : BlockShape (m + 1)) (a c : Kˣ) (j : ℤ) (hc : (T).ord (c : K) = -j)
    (ha : (e : ℤ) * (T).ord (a : K) = j * (m + 1 : ℤ)) :
    compactSlopeCutoff (m + 1) c e (parahoricOrderSliceTest C a) =
      SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m) (parahoricOrderSliceTest C a) := by
  rw [compactSlopeDeterminantCutoff m j _ e he c hc ha]
  apply congrArg (SchwartzBruhat.cutoff (compactJacquetSingleSlopeClopen m))
  ext g
  by_cases hg : g ∈ determinantOrderSlice (m + 1) ((T).ord (a : K))
  · simp only [determinantOrderCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_of_mem hg]
  · have ho : (T).ord (determinant g : K) ≠ (T).ord (a : K) := hg
    simp only [determinantOrderCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_of_notMem hg,
      parahoricOrderSliceTest_apply_ord, ho, and_false, ite_false]

end FixedSlope

end Langlands.BaseChange.CyclicJacquetTableRefinement
