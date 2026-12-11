import Langlands.BaseChange.CyclicInducedSlopeSliceTrace
import Langlands.BaseChange.CyclicInducedSlopeSumScaling
import Langlands.BaseChange.CyclicJacquetCompactSliceComparison
import Langlands.BaseChange.CyclicPartitionGermNormalization

/-! # The prescribed-slope order-slice traces of the compact germ representations -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergColumnTrace CyclicSteinbergRectangularParameters CyclicSteinbergRotationTrace
open CyclicJacquetTableRefinement RotationCosetTables TwistedVanDijk JacquetLanglands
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

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem centeredProductSlopeSlice [MeasurableSpace K] [BorelSpace K]
    {N n r : ℕ} (h : N = r * n) (hn : 0 < n) (hN : 0 < N) (hr : 0 < r)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (μF : Measure K) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[K] : Set K) = 1)
    (μ : Measure (GeneralLinear N K)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact K N) = 1) :
    let R := centeredSteinbergProduct.{u, v} F h hn hr (Circle.toUnits (κ ϖ))
    ∀ (hR : IsAdmissible R) (A : Module.End ℂ _) (_hA : IsKappaIntertwiner κ R A),
      (∀ x ∈ fixedVectors R (J0 K (fun a : Fin N => a.val / r)), A x = x) →
      ∀ (D : BlockShape N) (c a : Kˣ) (e d : ℕ) (k : ℤ), 0 < e →
        (T).ord (c : K) = -k → (T).ord (a : K) = d → (e : ℤ) * d = k * N →
        twistedDistribution μ R hR A (compactSlopeCutoff N c e (parahoricOrderSliceTest D a)) =
          cyclicOrderSliceSumAtRank D hN (T).residueCardinality n r (d : ℤ) := by
  cases n with
  | zero => omega
  | succ n =>
    cases N with
    | zero => omega
    | succ m =>
      let R := inducedSteinberg.{u, v} F h (Circle.toUnits (κ ϖ))
      intro _ hR A hA hfix D c a e d k he hc ha hs
      change twistedDistribution μ R hR A (compactSlopeCutoff (m + 1) c e
        (parahoricOrderSliceTest D a)) =
        cyclicOrderSliceSum D (T).residueCardinality (n + 1) r (d : ℤ)
      have hcol : (rotationParahoric hπ (columnShape h hr)).toSubgroup =
          J0 K (fun a : Fin (m + 1) => a.val / r) := by
        change J0 K (blkOf (columnShape h hr)) = _
        exact congrArg (J0 K) (funext fun a =>
          (blkOf_columnShape h hr a).trans (columnNumber_eq_div (finCongr h a)))
      have hfix' : ∀ x ∈ fixedVectors R (rotationParahoric hπ (columnShape h hr)).toSubgroup,
          A x = x := by
        rw [hcol]
        exact hfix
      have hs' : (e : ℤ) * (T).ord (a : K) = k * (m + 1 : ℤ) := by
        rw [ha]
        exact hs
      rw [compactSlopeCutoff_parahoricOrderSliceTest he D a c k hc hs']
      exact (cyclicJacquetCompactSlice_sum.{u, v} F hπ h hr κ μF μ A hA hR hκ hker
        hμF hμ hfix' D a).trans (congrArg (cyclicOrderSliceSum D (T).residueCardinality (n + 1) r) ha)

open Classical in
/-- The signed rotation pairings determine the prescribed-slope order-slice
trace of each partition representation as a finite sum. -/
def CyclicPartitionSlopeSliceSumStatement [MeasurableSpace K] [BorelSpace K]
    {s m r e : ℕ} (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle) (_hκ : Continuous κ)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] : Prop :=
  μF.real (𝒪[K] : Set K) = 1 →
  μG (standardMaximalCompact K (m + 1)) = 1 →
  (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K)) →
  let ζ := Circle.toUnits (κ ϖ)
  let P (β : s.Partition) := partitionSteinbergProduct.{u, v} F (partitionBlockShape β) hN hr he ζ
  ∀ (hP : ∀ β, IsAdmissible (P β)) (D : ∀ _β, Module.End ℂ _),
    (∀ β, IsKappaIntertwiner κ (P β) (D β)) →
    ∀ (k : ℤ), IsCoprime k (e : ℤ) →
      (∀ (values : s.Partition → ℂ) (α : BlockShape s),
        ∑ β, values β * twistedDistribution μG (P β) (hP β) (D β)
          (rotationCosetTest hπ (repeatShape (scaleShape α r (r * s) rfl hr) e (m + 1) hN)
            (k * (r * s : ℕ))) =
          (-1 : ℂ) ^ (((m + 1 : ℕ) : ℤ) * k - k * s) * howeGermShapePairing values α) →
      ∀ (β : s.Partition) (C : BlockShape (m + 1)) (c a : Kˣ),
        let b := partitionBlockShape β
        let B := scaleShape (scaleShape b r (r * s) rfl hr) e (m + 1) hN he
        ∀ (d : Fin B.length → ℕ), (T).ord (c : K) = -k →
          (∑ i, (d i : ℤ)) = (T).ord (a : K) → (∀ i, (e : ℤ) * d i = k * B.size i) →
          twistedDistribution μG (P β) (hP β) (D β)
            (compactSlopeCutoff (m + 1) c e (parahoricOrderSliceTest C a)) =
            cyclicInducedSlopeSliceSum B C (T).residueCardinality r d

open Classical in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicPartitionSlopeSliceSum [MeasurableSpace K] [BorelSpace K]
    {s m r e : ℕ} (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (μF : Measure K) [μF.IsAddHaarMeasure]
    (μG : Measure (GeneralLinear (m + 1) K)) [μG.IsHaarMeasure] :
    CyclicPartitionSlopeSliceSumStatement.{u, v} F hN hr he hπ κ hκ μF μG := by
  intro hμF hμG hker ζ P hP D hD k hk hpair β C c a b B d hc ha hs
  have hord : FML.ord K (ϖ : K) = 1 := by
    change FML.ord K (π : K) = 1
    rw [FML.ord_of_ne_zero K (coe_uniformizer_ne_zero hπ)]
    exact_mod_cast ord_coe_of_irreducible F hπ
  have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one (π := ϖ) hord
  have hq : IsResidueCardinality (F := K) (Nat.card (T).ResidueField) := rfl
  let R := blockSteinbergProduct.{u, v} (r := r) F b he hr ζ
  obtain ⟨hR, A, hA, hfix, heq⟩ :=
    cyclicPartitionGermNormalization.{u, v} F hN hr he hπ hϖ hq κ hκ μF μG
      hord hμF hμG hker hP D hD k hk hpair β
  let μi (i : Fin B.length) := glHaar K (B.size i)
  have hμi (i : Fin B.length) : μi i (standardMaximalCompact K (B.size i)) = 1 :=
    glHaar_integralGL K (B.size i)
  have hκK (g : GeneralLinear (m + 1) K) (hg : g ∈ standardMaximalCompact K (m + 1)) :
      κ (determinant g) = 1 := by
    have hdet := (T).determinantNorm_eq_one_of_mem_compact (m + 1)
      (standardMaximalCompact K (m + 1)) (isCompact_standardMaximalCompact K (m + 1)) g hg
    have ho : (T).ord (determinant g : K) = 0 :=
      (ord_eq_zero_iff_mem_ker_normalizedAbsUnits (determinant g)).mpr hdet
    exact (hker _).mpr (ho ▸ dvd_zero (r : ℤ))
  rw [heq]
  have htrace := cyclicInducedSlopeSliceTrace B C R hR κ hκ A hA μi μG
    hκK hμi hμG hπ c a e k d he hc ha hs
  change twistedDistribution μG ((LocalFieldData.ofInstances K).normalizedProductInduced B R)
      (isAdmissible_normalizedProductInduced B R hR) (inducedKappaIntertwiner B κ hκ R A hA)
      (compactSlopeCutoff (m + 1) c e (parahoricOrderSliceTest C a)) = _
  rw [htrace, cyclicInducedSlopeSliceSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => congrArg (fun x =>
    parahoricOrderSliceOrderWeight B (T).residueCardinality (fun i => (d i : ℤ)) * x) ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsize : B.size i = r * (e * b.size i) := Nat.mul_left_comm e r (b.size i)
  have hdiv : B.size i / r = e * b.size i := by
    rw [hsize, Nat.mul_div_cancel_left _ hr]
  rw [hdiv]
  let aᵢ : Kˣ := parahoricOrderSliceOrderUnit (d i : ℤ)
  exact centeredProductSlopeSlice.{u, v} F hsize (Nat.mul_pos he (b.positive i))
    (B.positive i) hr hπ κ hκ hker μF hμF (μi i) (hμi i) (hR i) (A i) (hA i) (hfix i)
    (parahoricOrderSliceBlockShape B C w i) c aᵢ e (d i) k he hc
    (ord_parahoricOrderSliceOrderUnit (d i : ℤ)) (hs i)

end Langlands.BaseChange
