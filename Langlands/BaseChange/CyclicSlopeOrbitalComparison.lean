import Langlands.BaseChange.CyclicCompactGermAtRank
import Langlands.BaseChange.CyclicPartitionSlopeSliceSum

/-! # Comparing prescribed-slope parahoric orbital values through the compact germs -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData QuotientIntegration RotationCosetTables Unramified
open BushnellKutzko BushnellKutzko.SplitTypeJacquet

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

private theorem parahoricOrderSliceTest_mem_biInvariant_Iwahori
    {K : Type u} [Field K] [TopologicalSpace K] [ValuativeRel K]
    [IsNonarchimedeanLocalField K] {m : ℕ} (C : BlockShape (m + 1)) (a : Kˣ) :
    parahoricOrderSliceTest C a ∈ TestFunction.biInvariant
      (J0 K (blkOf (BlockShape.singletons (m + 1)))) (J0 K (blkOf (BlockShape.singletons (m + 1)))) := by
  have ho {x : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
      (hx : InOrd (blkOf (BlockShape.singletons (m + 1))) x) : InOrd (blkOf C) x := by
    intro i j
    refine ⟨(hx i j).1, fun h => (hx i j).2 ?_⟩
    rw [IwahoriSliceTrace.blkOf_singletons, IwahoriSliceTrace.blkOf_singletons]
    exact Fin.lt_def.mp (lt_of_not_ge fun h' => h.not_ge (blockIndex_monotone C h'))
  have hle : J0 K (blkOf (BlockShape.singletons (m + 1))) ≤ J0 K (blkOf C) :=
    fun _ hg => ⟨ho hg.1, ho hg.2⟩
  exact TestFunction.biInvariant_antitone hle hle (parahoricOrderSliceTest_mem_biInvariant C a)

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false

local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData

open Classical in
set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem partitionSlopeOrbitalSum [MeasurableSpace K] [BorelSpace K]
    {s m r e : ℕ} (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (μF : Measure K) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[K] : Set K) = 1)
    (μ : Measure (GeneralLinear (m + 1) K)) [μ.IsHaarMeasure]
    (hμ : μ (standardMaximalCompact K (m + 1)) = 1)
    (γ : GeneralLinear (m + 1) K) (ν : Measure (LeftQuotient (glCentralizer γ)))
    (k : ℕ) (hk : IsCoprime (k : ℤ) (e : ℤ)) (c a : Kˣ) (hc : (T).ord (c : K) = -(k : ℤ))
    (ha : (T).ord (a : K) = ((k * (r * s) : ℕ) : ℤ)) (germs : s.Partition → ℂ)
    (hexp : IsCyclicCompactGermExpansion.{u, v} F hN hr he hπ κ μ γ ν k c germs)
    (C : BlockShape (m + 1)) :
    kappaOrbitalIntegral κ γ ν (parahoricOrderSliceTest C a) =
      ∑ β, germs β * cyclicInducedSlopeSliceSum
        (scaleShape (scaleShape (partitionBlockShape β) r (r * s) rfl hr) e (m + 1) hN he)
        C (T).residueCardinality r (fun i => k * (r * (partitionBlockShape β).size i)) := by
  obtain ⟨hP, A, hA, htable, hOrb⟩ := hexp
  rw [hOrb _ (parahoricOrderSliceTest_mem_biInvariant_Iwahori C a)]
  refine Finset.sum_congr rfl fun β _ => congrArg (fun x : ℂ => germs β * x) ?_
  let b := partitionBlockShape β
  let B := scaleShape (scaleShape b r (r * s) rfl hr) e (m + 1) hN he
  let d (i : Fin b.length) := k * (r * b.size i)
  have hsum : (∑ i, d i) = k * (r * s) := by
    simp only [d, ← Finset.mul_sum, b.sum_eq]
  have horder : (∑ i, (d i : ℤ)) = (T).ord (a : K) := by
    rw [ha]
    exact_mod_cast hsum
  have hslope (i : Fin B.length) : (e : ℤ) * d i = (k : ℤ) * B.size i := by
    exact_mod_cast Nat.mul_left_comm e k (r * b.size i)
  exact cyclicPartitionSlopeSliceSum.{u, v} F hN hr he hπ κ hκ μF μ hμF hμ hker
    hP A hA k hk htable β C c a d hc horder hslope

variable (E : PadicField.{v} p)

local notation "L" => E.Carrier
local notation "U" => E.canonicalTopologicalData

open Classical in
/-- The compact germ coefficient comparison implies the orbital comparison
on parahoric order slices with scaled margins. -/
def CyclicSlopeOrbitalComparisonStatement : Prop :=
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
          μ (standardMaximalCompact K (m + 1)) = 1 → μ' (standardMaximalCompact L (n + 1)) = 1 →
          ∀ (γ : GeneralLinear (m + 1) K) (ν : Measure (LeftQuotient (glCentralizer γ)))
            (γ' : GeneralLinear (n + 1) L) (ν' : Measure (LeftQuotient (glCentralizer γ')))
            (k : ℕ), IsCoprime (k : ℤ) (e : ℤ) →
            ∀ (c a : Kˣ) (c' a' : Lˣ),
              (T).ord (c : K) = -(k : ℤ) → (U).ord (c' : L) = -(k : ℤ) →
              (T).ord (a : K) = ((k * (r * s) : ℕ) : ℤ) → (U).ord (a' : L) = ((k * s : ℕ) : ℤ) →
              ∀ (germs germs' : s.Partition → ℂ) (z : ℂ),
                IsCyclicCompactGermExpansion.{u, v} F hF hr he hπ κ μ γ ν k c germs →
                IsCyclicCompactGermExpansion.{v, u} E hE Nat.one_pos he hπ' 1 μ' γ' ν' k c' germs' →
                (∀ β, germs β = z * germs' β) →
                let h : r * (n + 1) = m + 1 := by rw [← hE, one_mul, Nat.mul_left_comm, hF]
                ∀ (C : BlockShape (n + 1)),
                  kappaOrbitalIntegral κ γ ν (parahoricOrderSliceTest (scaleShape C r (m + 1) h hr) a) =
                    (z * cyclicInducedSlopeScalingFactor (m + 1) (n + 1) (T).residueCardinality (k * (r * s))) *
                      kappaOrbitalIntegral (1 : Lˣ →* Circle) γ' ν' (parahoricOrderSliceTest C a')

open Classical in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem cyclicSlopeOrbitalComparison : CyclicSlopeOrbitalComparisonStatement.{u, v} F E := by
  intro _ _ _ _ s m n r e hF hE hr he hq π hπ π' hπ' κ hκ hker μF _ μE _ hμF hμE
    μ _ μ' _ hμ hμ' γ ν γ' ν' k hk c a c' a' hc hc' ha ha' germs germs' z hG hG' hg h C
  have hker' (x : Lˣ) : (1 : Lˣ →* Circle) x = 1 ↔ (1 : ℤ) ∣ (U).ord (x : L) := by simp
  have ha'' : (U).ord (a' : L) = ((k * (1 * s) : ℕ) : ℤ) := by simpa only [one_mul] using ha'
  let C' := scaleShape C r (m + 1) h hr
  have hsum := partitionSlopeOrbitalSum.{u, v} F hF hr he hπ κ hκ hker μF hμF μ hμ
    γ ν k hk c a hc ha germs hG C'
  have hsum' := partitionSlopeOrbitalSum.{v, u} E hE Nat.one_pos he hπ' 1 continuous_const
    hker' μE hμE μ' hμ' γ' ν' k hk c' a' hc' ha'' germs' hG' C
  change kappaOrbitalIntegral κ γ ν (parahoricOrderSliceTest C' a) = _
  rw [hsum, hsum', Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  let b := partitionBlockShape β
  let B := scaleShape (scaleShape b 1 (1 * s) rfl Nat.one_pos) e (n + 1) hE he
  let B' := scaleShape (scaleShape b r (r * s) rfl hr) e (m + 1) hF he
  have hB : B' = scaleShape B r (m + 1) h hr := by
    refine BlockShape.ext_of_size rfl fun i => ?_
    change e * (r * b.size i) = r * (e * (1 * b.size i))
    rw [one_mul, Nat.mul_left_comm e r]
  let orders (i : Fin b.length) := k * b.size i
  have htotal : (∑ i, orders i) = k * s := by simp only [orders, ← Finset.mul_sum, b.sum_eq]
  have horders : (fun i : Fin b.length => k * (r * b.size i)) = fun i => r * orders i :=
    funext fun i => Nat.mul_left_comm k r _
  have hscale := cyclicInducedSlopeSumScaling h hr B C (T).residueCardinality
    (by exact_mod_cast Nat.zero_lt_one.trans (T).residueCardinality_gt_one) orders
  rw [htotal, Nat.mul_left_comm r k s, ← hq] at hscale
  have hscale' :
      cyclicInducedSlopeSliceSum B' C' (T).residueCardinality r (fun i => k * (r * b.size i)) =
        cyclicInducedSlopeScalingFactor (m + 1) (n + 1) (T).residueCardinality (k * (r * s)) *
          cyclicInducedSlopeSliceSum B C (U).residueCardinality 1 orders := by
    refine Eq.trans ?_ hscale
    have htransport (X Y : BlockShape (m + 1)) (hXY : X = Y) (hlen : X.length = Y.length)
        (d : Fin X.length → ℕ) :
        cyclicInducedSlopeSliceSum X C' (T).residueCardinality r d =
          cyclicInducedSlopeSliceSum Y C' (T).residueCardinality r (fun i => d ((finCongr hlen).symm i)) := by
      subst Y
      rfl
    exact (htransport B' _ hB rfl _).trans (congrArg _ horders)
  change germs β * cyclicInducedSlopeSliceSum B' C' (T).residueCardinality r
      (fun i => k * (r * b.size i)) = _
  rw [hg β, hscale']
  simp only [one_mul]
  ring

end Langlands.BaseChange
