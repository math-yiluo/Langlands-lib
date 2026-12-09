import Langlands.Representation.Archimedean.CoverOppositeDisplacement
import Langlands.Representation.Archimedean.CoverOppositeWeightFiniteness

/-!
# Decay of the opposite weight in logarithmic coordinates

Conjugation reduces a displacement to a neighborhood where the logarithm is
bounded. The growth of the inverse conjugation then bounds the coordinate
polynomially in the displacement.
-/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Archimedean Langlands.LinearLieGroup
open scoped Topology

namespace Langlands.RealReductive

section ContractingAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  [FiniteDimensional ℝ 𝔸]

omit [CompleteSpace 𝔸] in
private theorem unitConjugation_mem_contractionSpace {q u : 𝔸ˣ} (hu : Commute q u)
    {x : 𝔸} (hx : x ∈ contractionSpace q) :
    unitConjugation u x ∈ contractionSpace q := by
  have h := ((unitConjugation u).continuous_of_finiteDimensional.tendsto 0).comp
    (mem_contractionSpace.mp hx)
  have hc (j : ℕ) : (q ^ j)⁻¹ * u = u * (q ^ j)⁻¹ := (hu.pow_left j).inv_left.eq
  rw [map_zero] at h
  simpa only [mem_contractionSpace, Function.comp_def, unitConjugation_comp, hc] using h

omit [CompleteSpace 𝔸] in
private theorem exists_pow_norm_unitConjugation_le_half (q : 𝔸ˣ) :
    ∃ m : ℕ, ∀ x ∈ contractionSpace q,
      ‖unitConjugation (q ^ m)⁻¹ x‖ ≤ (1 / 2 : ℝ) * ‖x‖ := by
  let C := contractionSpace q
  let e := Module.finBasis ℝ C
  obtain ⟨B, hB, hB'⟩ := e.exists_opNorm_le (F := 𝔸)
  let ε : ℝ := (1 / 2) / B
  have hε : 0 < ε := div_pos (by norm_num) hB
  have he (i : _) : ∀ᶠ m : ℕ in atTop, ‖unitConjugation (q ^ m)⁻¹ (e i : 𝔸)‖ < ε := by
    simpa only [dist_zero_right] using
      (Metric.tendsto_nhds.mp (mem_contractionSpace.mp (e i).2) ε hε)
  obtain ⟨m, hm⟩ := (eventually_all.mpr he).exists
  let T : C →L[ℝ] 𝔸 := ((unitConjugation (q ^ m)⁻¹).comp C.subtype).toContinuousLinearMap
  have hT : ‖T‖ ≤ (1 / 2 : ℝ) := by
    have h := hB' (u := T) hε.le (fun i => (hm i).le)
    rwa [mul_div_cancel₀ _ hB.ne'] at h
  refine ⟨m, fun x hx => ?_⟩
  exact (T.le_opNorm ⟨x, hx⟩).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg x))

private theorem lieSubmodule_contractionSubgroup_top (q : 𝔸ˣ) :
    lieSubmodule (contractionSubgroup (⊤ : Subgroup 𝔸ˣ) q)
      (isClosed_contractionSubgroup isClosed_univ q) = contractionSpace q := by
  have hL : IsClosed ((⊤ : Subgroup 𝔸ˣ) : Set 𝔸ˣ) := isClosed_univ
  rw [lieSubmodule_contractionSubgroup hL q, show lieSubmodule ⊤ hL = ⊤ from by
    ext y
    simp [mem_lieSubmodule], top_inf_eq]

private theorem exists_norm_le_of_exp_sub_one_norm_lt (q : 𝔸ˣ) :
    ∃ ε > (0 : ℝ), ∃ B > (0 : ℝ), ∀ x ∈ contractionSpace q,
      ‖NormedSpace.exp x - 1‖ < ε → ‖x‖ ≤ B := by
  let L : Subgroup 𝔸ˣ := ⊤
  have hL : IsClosed (L : Set 𝔸ˣ) := isClosed_univ
  have hq : q ∈ L := Subgroup.mem_top q
  let N := contractionSubgroup L q
  have hC : lieSubmodule N (isClosed_contractionSubgroup hL q) = contractionSpace q :=
    lieSubmodule_contractionSubgroup_top q
  obtain ⟨U, f, hU, h1, hf, hlog⟩ :=
    exists_contractionLog_extension hL hq (contractionSubgroup L q).one_mem
  have hUn : U ∈ 𝓝 (1 : 𝔸) := hU.mem_nhds h1
  have hfn : f ⁻¹' Metric.ball (f 1) 1 ∈ 𝓝 (1 : 𝔸) :=
    (hf.continuousOn.continuousAt hUn).preimage_mem_nhds (Metric.ball_mem_nhds _ zero_lt_one)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hUn hfn)
  refine ⟨ε, hε, ‖f 1‖ + 1, by positivity, fun x hx hxε => ?_⟩
  have hBij := bijOn_expUnit_contractionSubgroup hL hq
  have hx' : x ∈ lieSubmodule N (isClosed_contractionSubgroup hL q) := hC ▸ hx
  obtain ⟨hzU, hzf⟩ := hball (show (expUnit 𝔸 x : 𝔸) ∈ Metric.ball 1 ε by
    simpa only [Metric.mem_ball, dist_eq_norm, coe_expUnit] using hxε)
  obtain ⟨hfN, hfe⟩ := hlog (expUnit 𝔸 x) (hBij.mapsTo hx') hzU
  have heq : f (expUnit 𝔸 x : 𝔸) = x := hBij.injOn hfN hx' hfe
  have hlt : ‖x - f 1‖ < 1 := by
    simpa only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, heq] using hzf
  calc
    ‖x‖ = ‖(x - f 1) + f 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖x - f 1‖ + ‖f 1‖ := norm_add_le _ _
    _ ≤ ‖f 1‖ + 1 := by linarith

private theorem exists_dyadic_scale {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) :
    ∃ j : ℕ, (1 / 2 : ℝ) ^ j * r < ε ∧
      (2 : ℝ) ^ j ≤ (1 + 2 / ε) * (1 + r) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / ε) (show (1 : ℝ) < 2 by norm_num)
  have h : ∃ n : ℕ, r < ε * (2 : ℝ) ^ n :=
    ⟨n, by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn⟩
  let j := Nat.find h
  refine ⟨j, ?_, ?_⟩
  · rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, inv_pow, mul_comm, ← div_eq_mul_inv,
      div_lt_iff₀ (by positivity)]
    exact Nat.find_spec h
  · have hA : 0 ≤ 2 / ε := by positivity
    cases hj : j with
    | zero =>
      rw [pow_zero]
      nlinarith [mul_nonneg hA hr]
    | succ i =>
      have hi : ε * (2 : ℝ) ^ i ≤ r :=
        le_of_not_gt (Nat.find_min h (show i < j from hj ▸ Nat.lt_succ_self i))
      calc
        (2 : ℝ) ^ (i + 1) = (2 / ε) * (ε * 2 ^ i) := by
          rw [pow_succ]
          field_simp
        _ ≤ (2 / ε) * r := mul_le_mul_of_nonneg_left hi hA
        _ ≤ (1 + 2 / ε) * (1 + r) := by nlinarith

/-- On a contracting subspace the logarithmic coordinate has at most polynomial growth
in the ambient displacement of the exponential. -/
theorem exists_norm_le_pow_norm_exp_sub_one (q : 𝔸ˣ) :
    ∃ B > (0 : ℝ), ∃ d : ℕ, ∀ x ∈ contractionSpace q,
      ‖x‖ ≤ B * (1 + ‖NormedSpace.exp x - 1‖) ^ d := by
  obtain ⟨m, hm⟩ := exists_pow_norm_unitConjugation_le_half q
  obtain ⟨ε, hε, B, hB, hlog⟩ := exists_norm_le_of_exp_sub_one_norm_lt q
  let u := (q ^ m)⁻¹
  have hqu : Commute q u := ((Commute.refl q).pow_right m).inv_right
  have hc (j : ℕ) (y : 𝔸) (hy : y ∈ contractionSpace q) :
      ‖unitConjugation (u ^ j) y‖ ≤ (1 / 2 : ℝ) ^ j * ‖y‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' u, ← unitConjugation_comp, pow_succ' (1 / 2 : ℝ), mul_assoc]
      exact (hm _ (unitConjugation_mem_contractionSpace (hqu.pow_right j) hy)).trans
        (mul_le_mul_of_nonneg_left ih (by norm_num))
  let T := (unitConjugation u⁻¹ : 𝔸 →ₗ[ℝ] 𝔸).toContinuousLinearMap
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ‖T‖ (show (1 : ℝ) < 2 by norm_num)
  have hback (j : ℕ) (y : 𝔸) :
      ‖unitConjugation (u⁻¹ ^ j) y‖ ≤ ((2 : ℝ) ^ d) ^ j * ‖y‖ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ' (u⁻¹), ← unitConjugation_comp, pow_succ' ((2 : ℝ) ^ d), mul_assoc]
      exact (T.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left ih (by positivity)))
  refine ⟨(1 + 2 / ε) ^ d * B, by positivity, d, fun x hx => ?_⟩
  let r := ‖NormedSpace.exp x - 1‖
  obtain ⟨j, hj, hj'⟩ := exists_dyadic_scale hε (norm_nonneg (NormedSpace.exp x - 1))
  let z := unitConjugation (u ^ j) x
  have he := congrArg (fun a : 𝔸ˣ => (a : 𝔸)) (expUnit_unitConjugation (u ^ j) x)
  change NormedSpace.exp z = unitConjugation (u ^ j) (NormedSpace.exp x) at he
  have hdisp : NormedSpace.exp z - 1 = unitConjugation (u ^ j) (NormedSpace.exp x - 1) := by
    rw [map_sub, unitConjugation_one, he]
  have hxL : x ∈ lieSubmodule (contractionSubgroup (⊤ : Subgroup 𝔸ˣ) q)
      (isClosed_contractionSubgroup isClosed_univ q) := lieSubmodule_contractionSubgroup_top q ▸ hx
  have hmem : NormedSpace.exp x - 1 ∈ contractionSpace q := by
    have hunit := (mem_lieSubmodule _).mp hxL (1 : ℝ)
    simpa only [one_smul, coe_expUnit] using (mem_contractionSubgroup_iff_sub_one.mp hunit).2
  have hz : ‖z‖ ≤ B := by
    apply hlog z (unitConjugation_mem_contractionSpace (hqu.pow_right j) hx)
    rw [hdisp]
    exact lt_of_le_of_lt (hc j _ hmem) hj
  have hinv := hback j z
  rw [inv_pow, show z = unitConjugation (u ^ j) x from rfl, unitConjugation_inv_apply] at hinv
  have hpow : ((2 : ℝ) ^ d) ^ j = ((2 : ℝ) ^ j) ^ d := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  calc
    ‖x‖ ≤ ((2 : ℝ) ^ d) ^ j * ‖z‖ := hinv
    _ ≤ ((2 : ℝ) ^ j) ^ d * B := by
      rw [hpow]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    _ ≤ ((1 + 2 / ε) * (1 + r)) ^ d * B := by gcongr
    _ = (1 + 2 / ε) ^ d * B * (1 + r) ^ d := by rw [mul_pow, mul_right_comm]

end ContractingAlgebra

namespace ParabolicPair

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "W" => P.oppositePair.nilradicalLieSpace
local notation "κ" => P.coverCompactCoordinate p hp hP

/-- The compact opposite weight evaluated on the lifted opposite logarithmic coordinates. -/
def coverOppositeCoordinateWeight (Y : W) : ℝ :=
  P.coverCompactOppositeWeight p (κ (R.coverExp p (Y : R.lieAlgebra)))

local notation "ω" => P.coverOppositeCoordinateWeight p hp hP

theorem continuous_coverOppositeCoordinateWeight : Continuous ω := by
  have hproj : Continuous (fun k : R.coverMaximalCompact p =>
      (⟨p k, k.2⟩ : R.maximalCompact)) :=
    (hp.isLocalHomeomorph.continuous.comp continuous_subtype_val).subtype_mk _
  exact (P.continuous_compactOppositeWeight.comp hproj).comp
    ((P.continuous_coverCompactCoordinate p hp hP).comp
      ((R.continuous_coverExp p hp).comp continuous_subtype_val))

theorem coverOppositeCoordinateWeight_mem_Icc (Y : W) : ω Y ∈ Set.Icc (0 : ℝ) 1 :=
  P.compactOppositeWeight_mem_Icc _

theorem coverOppositeCoordinateWeight_zero : ω 0 = 1 := by
  unfold coverOppositeCoordinateWeight
  rw [show (↑(0 : W) : R.lieAlgebra) = 0 from rfl, R.coverExp_zero p hp,
    show κ 1 = 1 from P.coverCompactCoordinate_compact p hp hP 1]
  exact (congrArg P.compactOppositeWeight (Subtype.ext (map_one p))).trans
    P.compactOppositeWeight_one

private theorem exists_coverOppositeCoordinate_factor (Y : W) :
    ∃ b ∈ P.parabolicUnits,
      R.toUnits (p (κ (R.coverExp p (Y : R.lieAlgebra)))) * b = expUnit 𝔸 (Y : 𝔸) := by
  let g := R.coverExp p (Y : R.lieAlgebra)
  let k := κ g
  have hcoset := P.coverCompactQuotientMap_coverCompactCoordinate p hp hP g
  rw [P.coverCompactQuotientMap_mk] at hcoset
  have hb : (k : E)⁻¹ * g ∈ P.coverContractingParabolic p := QuotientGroup.eq.mp hcoset
  refine ⟨R.toUnits (p ((k : E)⁻¹ * g)), hb, ?_⟩
  change R.toUnits (p k) * R.toUnits (p ((k : E)⁻¹ * g)) = _
  rw [← map_mul, ← map_mul, mul_inv_cancel_left]
  exact (congrArg R.toUnits (R.project_coverExp p hp (Y : R.lieAlgebra))).trans
    (R.toUnits_exp (Y : R.lieAlgebra))

theorem coverOppositeCoordinateWeight_eq_one_iff (Y : W) : ω Y = 1 ↔ Y = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ P.coverOppositeCoordinateWeight_zero p hp hP⟩
  obtain ⟨b, hb, hkb⟩ := P.exists_coverOppositeCoordinate_factor p hp hP Y
  have hY := P.oppositePair.nilradical_le_contractionSpace Y.2
  have hn := P.oppositePair.expUnit_mem_contractUnits (Y : R.lieAlgebra).2 hY
  have he := (P.compactOppositeWeight_eq_one_iff_oppositeFactor_eq_one _ hkb hb hn).mp h
  have hL : IsClosed ((⊤ : Subgroup 𝔸ˣ) : Set 𝔸ˣ) := isClosed_univ
  let q := P.oppositePair.regularUnit
  have hC := lieSubmodule_contractionSubgroup_top q
  have hy₀ : (Y : 𝔸) = 0 :=
    (bijOn_expUnit_contractionSubgroup hL (Subgroup.mem_top q)).injOn (hC ▸ hY)
      (hC ▸ (contractionSpace q).zero_mem) (he.trans (Units.ext NormedSpace.exp_zero).symm)
  exact Subtype.ext (Subtype.ext hy₀)

/-- A fixed power of the weight absorbs one power of logarithmic coordinate growth. -/
theorem exists_mul_pow_coverOppositeCoordinateWeight_le :
    ∃ d : ℕ, ∃ B > (0 : ℝ), ∀ Y : W, (1 + ‖Y‖) * ω Y ^ d ≤ B := by
  obtain ⟨A, hA, d, hlog⟩ := exists_norm_le_pow_norm_exp_sub_one P.oppositePair.regularUnit
  obtain ⟨B, hB, hdisp⟩ := P.exists_compactOppositeWeight_mul_norm_sq_sub_one_le
  refine ⟨d, (1 + A) * (B + 2) ^ d, by positivity, fun Y => ?_⟩
  obtain ⟨b, hb, hkb⟩ := P.exists_coverOppositeCoordinate_factor p hp hP Y
  have hY := P.oppositePair.nilradical_le_contractionSpace Y.2
  have hn := P.oppositePair.expUnit_mem_contractUnits (Y : R.lieAlgebra).2 hY
  let w := ω Y
  let r := ‖NormedSpace.exp (Y : 𝔸) - 1‖
  have hwrange := P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y
  have hw : w * r ^ 2 ≤ B := by
    simpa only [w, r, coverOppositeCoordinateWeight, coverCompactOppositeWeight, coe_expUnit] using
      hdisp _ hkb hb hn
  have hr : r ≤ 1 + r ^ 2 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have hwr : (1 + r) * w ≤ B + 2 := calc
    (1 + r) * w ≤ (1 + (1 + r ^ 2)) * w :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hr) hwrange.1
    _ = 2 * w + w * r ^ 2 := by ring
    _ ≤ B + 2 := by linarith [hwrange.2]
  have hpow : 1 ≤ (1 + r) ^ d := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  have hnorm : 1 + ‖Y‖ ≤ (1 + A) * (1 + r) ^ d := by
    have h := add_le_add hpow (hlog (Y : 𝔸) hY)
    rw [add_mul, one_mul]
    exact h
  calc
    (1 + ‖Y‖) * w ^ d ≤ ((1 + A) * (1 + r) ^ d) * w ^ d :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg hwrange.1 _)
    _ = (1 + A) * ((1 + r) * w) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ (1 + A) * (B + 2) ^ d := by
      have hnonneg : 0 ≤ (1 + r) * w :=
        mul_nonneg (by dsimp only [r]; positivity) hwrange.1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hnonneg hwr d) (by positivity)

/-- Arbitrary polynomial coordinate growth is bounded after multiplication by a
sufficient power of the weight. -/
theorem exists_pow_mul_coverOppositeCoordinateWeight_pow_le (m : ℕ) :
    ∃ N : ℕ, ∃ B > (0 : ℝ), ∀ Y : W, (1 + ‖Y‖) ^ m * ω Y ^ N ≤ B := by
  obtain ⟨d, B, hB, h⟩ := P.exists_mul_pow_coverOppositeCoordinateWeight_le p hp hP
  refine ⟨d * m, B ^ m, pow_pos hB _, fun Y => ?_⟩
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀
    (mul_nonneg (by positivity) (pow_nonneg (P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y).1 _))
    (h Y) m

theorem isCompact_coverOppositeCoordinateWeight_superlevel :
    IsCompact {Y : W | (1 / 2 : ℝ) ≤ ω Y} := by
  obtain ⟨d, B, _, hB⟩ := P.exists_mul_pow_coverOppositeCoordinateWeight_le p hp hP
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le continuous_const (P.continuous_coverOppositeCoordinateWeight p hp hP)) ?_
  refine (Metric.isBounded_iff_subset_closedBall (0 : W)).mpr
    ⟨B / (1 / 2 : ℝ) ^ d, fun Y hY => ?_⟩
  have hpw : (1 / 2 : ℝ) ^ d ≤ ω Y ^ d := pow_le_pow_left₀ (by norm_num) hY d
  have hYB : ‖Y‖ * (1 / 2 : ℝ) ^ d ≤ B := calc
    ‖Y‖ * (1 / 2 : ℝ) ^ d ≤ ‖Y‖ * ω Y ^ d :=
      mul_le_mul_of_nonneg_left hpw (norm_nonneg Y)
    _ ≤ (1 + ‖Y‖) * ω Y ^ d := by
      apply mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      exact pow_nonneg (P.coverOppositeCoordinateWeight_mem_Icc p hp hP Y).1 _
    _ ≤ B := hB Y
  simpa only [Metric.mem_closedBall, dist_zero_right] using (le_div_iff₀ (by positivity)).mpr hYB

end ParabolicPair

end Langlands.RealReductive
