import Langlands.Covering.KazhdanPatterson.KPFixedCentreRayPower
import Langlands.Covering.KazhdanPatterson.KPSplitPowerFiber
import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity

/-! # Matching contracting tests with prescribed root valuations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape GeneralLinear.Iwasawa Jacquet JacquetLanglands HarmonicAnalysis
open Conductor Conductor.SphericalCyclicity MeasureTheory BaseChange
open NormalizedTwoCocycle.Extension (projection projection_inl inl)
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n k : ℕ}
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "B" => singletons (r + 1)

/-- Every root of a split ray power has the prescribed ordered valuations. -/
theorem IsKPSplitRayPower.root (hn : n ≠ 0) {x : G}
    (hx : IsKPSplitRayPower n k (x ^ n)) : IsKPSplitRayPower 1 k x := by
  obtain ⟨i, b, hi, hv, he⟩ := hx
  have hx' : (i * x * i⁻¹) ^ n = diagonalUnits b ^ n := by
    rw [conj_pow, ← he, ← mul_assoc i, mul_inv_cancel_left, mul_inv_cancel_right]
  obtain ⟨z, hz⟩ := (kpSplitPowerFiberEquiv b hi).surjective ⟨_, hx'⟩
  let a := fun j => (z j).val * b j
  have ha : diagonalUnits a = i * x * i⁻¹ := congrArg Subtype.val hz
  have hp : a ^ n = b ^ n := kpSplitRoot_pow b z
  have hinj : Function.Injective (a ^ n) := hp.symm ▸ hi
  refine ⟨i, a, ?_, ?_, by rw [pow_one, ha, ← mul_assoc i⁻¹, inv_mul_cancel_left, inv_mul_cancel_right]⟩
  · rw [pow_one]
    intro j l h
    apply hinj
    simp only [Pi.pow_apply, h]
  · intro j
    rw [← hv]
    have heq := congrArg (fun u : Fˣ => v (u : F)) (congrFun hp j)
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] at heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (pow_lt_pow_left₀ h zero_le hn).ne heq
    · exact (pow_lt_pow_left₀ h zero_le hn).ne heq.symm

/-- Both sides of a pair of local tests have the specified split geometry. -/
def HasKPRaySupport {E : Type} [Group E] (p : E →* G) (n k : ℕ)
    (f : G → ℂ) (ft : E → ℂ) : Prop :=
  (∀ x, f x ≠ 0 → IsKPSplitRayPower 1 k x ∧ IsRegularSemisimple x) ∧
  ∀ y, ft y ≠ 0 → IsKPSplitRayPower n k (p y) ∧ y ∈ goodRegularLocus p

variable [CharZero F] [NeZero n] [Fintype (rootsOfUnity n F)]

set_option maxHeartbeats 1400000 in
/-- One central Haar normalization and one principal level work simultaneously
for all the contracting tests and all smooth scalar characters. -/
theorem kpContractingTest_matching (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    let σ := κ.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (r+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center σ.Extension)]
      [BorelSpace (Subgroup.center σ.Extension)] (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
    ∃ d : ℕ, 0 < d ∧ letI : MeasurableSpace σ.Extension := borel _
      ∀ (m : Measure σ.Extension)
      (K : OpenSubgroup σ.Extension) (hK : IsCompact (K : Set σ.Extension)),
      (∀ y ∈ K, projection σ y ∈ principalLevelSubgroup F r d) →
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (k : ℕ), 0 < k →
      let ft := kpContractingTest m K hK (coverBlockScalarPower B σ n (kpRayScalar B)) k
      ∃ f : SchwartzBruhat G, HasKPRaySupport (projection σ) n k f ft ∧
        (∀ x, f x = kpStarPullback hn κ H c ε ft x) ∧
        ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → AreKPCentralAverageMatching hn κ H c ε μ ν ω f ft := by
  intro σ hσ D
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  intro _ _ _ _ μ _
  obtain ⟨ν, hν, hm⟩ := kpRegularStarPullbackTest (Nat.succ_pos r) hn hζ κ H c hH hσ D μ
  let : MeasurableSpace σ.Extension := borel _
  obtain ⟨d, hd, hs⟩ := kpContractingTest_power_level σ hn
  refine ⟨ν, hν, d, hd, ?_⟩
  intro m K hK hl ε k hk ft
  have hft (y) (hy : ft y ≠ 0) := hs m K hK hl hk hy
  obtain ⟨f, hf, hmatch⟩ := hm ε ft (by
    intro y hy
    obtain ⟨⟨i, b, _, _, he⟩, _, hr⟩ := hft y hy
    refine ⟨?_, hr⟩
    change projection σ y ∈ determinantPowerSubgroup n (r+1) F
    have hp : projection σ y = (i⁻¹ * diagonalUnits b * i) ^ n := by
      rw [← he]
      simpa only [inv_inv] using (conj_pow (a := i⁻¹) (b := diagonalUnits b) (i := n)).symm
    rw [hp, mem_determinantPowerSubgroup, map_pow]
    exact ⟨_, rfl⟩)
  refine ⟨f, ⟨?_, hft⟩, hf, hmatch⟩
  intro x hx
  by_contra h
  apply hx
  rw [hf, kpStarPullback, Finset.sum_eq_zero, mul_zero, zero_div]
  intro a _
  suffices ft (inl σ a * kpTwistedStarMap hn κ H c x) = 0 from mul_eq_zero_of_left this _
  by_contra ha
  have hp : projection σ (inl σ a * kpTwistedStarMap hn κ H c x) = x ^ n := by
    rw [map_mul, projection_inl, one_mul, projection_kpTwistedStarMap]
  have h1 := (hft _ ha).1
  have h2 := (hft _ ha).2.2
  rw [hp] at h1 h2
  exact h ⟨h1.root (NeZero.ne n), kpRegular_of_regular_pow h2⟩

end Langlands.KazhdanPatterson
