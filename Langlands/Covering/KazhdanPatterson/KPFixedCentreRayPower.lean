import Langlands.Covering.KazhdanPatterson.KPFixedCentreRaySupport
import Langlands.Covering.KazhdanPatterson.KPRankOneJacquetNonsplit
import Langlands.Covering.KazhdanPatterson.CoverCartanLattice
import Langlands.Covering.KazhdanPatterson.KPTraceStarOrbits
import Langlands.Covering.KazhdanPatterson.KPClassPowerLifts

/-! # Good regular powers in the contracting tests -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa Jacquet JacquetLanglands
open Conductor Conductor.SphericalCyclicity MeasureTheory BaseChange
open NormalizedTwoCocycle.Extension (projection projection_surjective)
attribute [local instance] trivialCoefficientAction LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] {r n : ℕ}

/-- Every lift of a regular semisimple power is good. -/
theorem kp_good_of_regular_power (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    {x : σ.Extension} {g : GeneralLinear r F} (he : projection σ x = g ^ n)
    (hr : IsRegularSemisimple (g ^ n)) : IsGoodCoverElement (projection σ) x := by
  obtain ⟨w, hw⟩ := projection_surjective σ g
  have hz : x * (w ^ n)⁻¹ ∈ Subgroup.center σ.Extension := by
    apply σ.ker_projection_le_center
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hw, he, mul_inv_cancel]
  intro y hy
  have hy' : projection σ y ∈ glCentralizer (g ^ n) := by
    rw [← he, glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact hy
  rw [glCentralizer_pow_of_regular hr, glCentralizer_eq_centralizer,
    Subgroup.mem_centralizer_singleton_iff, ← hw] at hy'
  have hc : Commute y (x * (w ^ n)⁻¹) := Subgroup.mem_center_iff.mp hz y
  have h : Commute y (w ^ n) := (pow_commute_of_commute_projection σ
    (show Commute (projection σ y) (projection σ w) from hy').symm).symm
  simpa only [inv_mul_cancel_right] using hc.mul_right h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "v" => ValuativeRel.valuation F
local notation "G" => GeneralLinear (r + 1) F
local notation "J" => principalLevelSubgroup F r
local notation "B" => singletons (r + 1)

/-- A single principal level makes every sufficiently small diagonal an
`n`-th power inside the diagonal torus. -/
theorem kp_exists_diagonal_power_level (r : ℕ) (hn : (n : F) ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ b : Fin (r+1) → Fˣ, diagonalUnits b ∈ principalLevelSubgroup F r d →
      ∃ c : Fin (r+1) → Fˣ, c ^ n = b := by
  let P := (Units.val '' (localFieldUnitPowers n hn : Set Fˣ) : Set F)
  let U := ⋂ j : Fin (r+1), (fun x : GeneralLinear (r+1) F => x.val j j) ⁻¹' P
  have ho : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro j
    have hv : Continuous (fun x : GeneralLinear (r+1) F => x.val) := Units.continuous_val
    exact (isOpen_unitPowers n hn).preimage
      ((continuous_apply j).comp ((continuous_apply j).comp hv))
  have h1 : (1 : GeneralLinear (r+1) F) ∈ U := by
    apply Set.mem_iInter.mpr
    intro j
    change (1 : Matrix (Fin (r+1)) (Fin (r+1)) F) j j ∈ P
    rw [Matrix.one_apply_eq]
    exact ⟨1, (localFieldUnitPowers n hn).one_mem, rfl⟩
  obtain ⟨d, hd, hu⟩ := exists_pos_principalLevelOpenSubgroup_subset F r (ho.mem_nhds h1)
  refine ⟨d, hd, fun b hb => ?_⟩
  have h (j : Fin (r+1)) : ∃ c : Fˣ, c ^ n = b j := by
    have hj : (diagonalUnits b).val j j ∈ P := Set.mem_iInter.mp (hu hb) j
    rw [diagonalUnits_val, Matrix.diagonal_apply_eq] at hj
    obtain ⟨c, hc⟩ := (mem_unitPowers_iff n hn _).mp hj
    exact ⟨c, Units.ext hc⟩
  choose c hc using h
  exact ⟨c, funext hc⟩

/-- A split power with a root whose ordered valuations are prescribed
by the original ray at the given exponent. -/
def IsKPSplitRayPower (n k : ℕ) (g : G) : Prop :=
  ∃ (i : G) (b : Fin (r+1) → Fˣ), Function.Injective (b ^ n) ∧
    (∀ j, v (b j : F) = v (((kpRayScalar B ^ k) j : Fˣ) : F)) ∧
    i⁻¹ * (diagonalUnits b) ^ n * i = g

variable (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] [T2Space σ.Extension]
  [MeasurableSpace σ.Extension]
local notation "t" => coverBlockScalarPower (singletons (r+1)) σ n (kpRayScalar (singletons (r+1)))

/-- The depth bound for good regular power support is independent of the
positive ray exponent, the Haar normalization and the subgroup above it. -/
theorem kpContractingTest_power_level (hn : (n : F) ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ (μ : Measure σ.Extension) (K : OpenSubgroup σ.Extension)
      (hK : IsCompact (K : Set σ.Extension)), (∀ x ∈ K, projection σ x ∈ J d) →
      ∀ {k : ℕ}, 0 < k → ∀ {x : σ.Extension}, kpContractingTest μ K hK t k x ≠ 0 →
        IsKPSplitRayPower n k (projection σ x) ∧ x ∈ goodRegularLocus (projection σ) := by
  obtain ⟨d, hd, hd'⟩ := kp_exists_diagonal_power_level r hn
  refine ⟨d, hd, ?_⟩
  intro μ K hK hl k hk x hx
  obtain ⟨i, _, b, hb, hv, hs, he⟩ := kpContractingTest_diagonal σ μ K hK hn hd hl hk hx
  obtain ⟨c, hc⟩ := hd' _ hb
  let a : Fin (r+1) → Fˣ := kpRayScalar B ^ k
  have ha : a ^ n = ((kpRayScalar B : Fin (r+1) → Fˣ) ^ n) ^ k := by
    rw [show a = (kpRayScalar B : Fin (r+1) → Fˣ) ^ k from rfl, ← pow_mul, mul_comm, pow_mul]
  have heq : (a * c) ^ n = b := by rw [mul_pow, hc, ha, mul_inv_cancel_left]
  have hinj : Function.Injective ((a * c) ^ n) := by
    rw [heq]
    exact fun j l h => hs.injective (congrArg (fun u : Fˣ => v (u : F)) h)
  have hg : i⁻¹ * diagonalUnits (a * c) ^ n * i = projection σ x := by
    rw [← map_pow, heq, he]
  refine ⟨⟨i, a * c, hinj, ?_, hg⟩, ?_⟩
  · intro j
    have hv' := hv j
    rw [← heq, ← ha] at hv'
    simp only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] at hv'
    have hn' : n ≠ 0 := by rintro rfl; exact hn (by simp)
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact (pow_lt_pow_left₀ h zero_le hn').ne hv'
    · exact (pow_lt_pow_left₀ h zero_le hn').ne hv'.symm
  · have hr := kpContractingTest_regular σ μ K hK hn
      (fun y hy => principalLevelSubgroup_antitone F r hd (hl y hy)) hk hx
    refine ⟨?_, hr⟩
    have hp : projection σ x = (i⁻¹ * diagonalUnits (a * c) * i) ^ n := by
      rw [← hg]
      simpa only [inv_inv] using (conj_pow (a := i⁻¹) (b := diagonalUnits (a * c)) (i := n)).symm
    exact kp_good_of_regular_power σ hp (hp ▸ hr)

end Langlands.KazhdanPatterson
