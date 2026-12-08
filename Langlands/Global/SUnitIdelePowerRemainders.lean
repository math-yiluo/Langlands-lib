import Langlands.Global.Arithmetic.SUnitIdeleTopology
import Langlands.Global.IntegralFiniteAdeles
import Langlands.Global.NormOneIdeleClassCompact

/-!
# `n`-th power remainders of `S`-unit ideles

An idele whose coordinates have norm one at every finite place outside a finite set `S` is the
product of an `n`-th power of an idele and of an element of a fixed compact set.
See `SUnitIdelePowerRemainders.md`.
-/

noncomputable section

universe u

namespace Langlands.Global.SUnitIdelePowerRemainders

open Langlands.Global Langlands.Global.Arithmetic.SUnitIdeleTopology
open Langlands.ClassFieldTheory.Global Langlands.Global.Arithmetic.IdeleSUnits
open Set Metric

section Field

variable {L : Type*} [NormedField L]

/-- In a normed field with an element `a` of norm in `(0, 1)`, every unit is an `n`-th power
times a unit whose norm lies in `[‖a‖ ^ n, 1]`. -/
theorem exists_pow_remainder {a : L} (ha₀ : 0 < ‖a‖) (ha₁ : ‖a‖ < 1) {n : ℕ} (hn : 0 < n)
    (y : Lˣ) : ∃ s : Lˣ, ‖a‖ ^ n ≤ ‖((y * (s ^ n)⁻¹ : Lˣ) : L)‖ ∧
      ‖((y * (s ^ n)⁻¹ : Lˣ) : L)‖ ≤ 1 := by
  have hc₀ : 0 < ‖a‖ ^ n := pow_pos ha₀ n
  have hc₁ : ‖a‖ ^ n < 1 := pow_lt_one₀ ha₀.le ha₁ hn.ne'
  have hb : 1 < (‖a‖ ^ n)⁻¹ := (one_lt_inv₀ hc₀).mpr hc₁
  have hb₀ : 0 < (‖a‖ ^ n)⁻¹ := inv_pos.mpr hc₀
  obtain ⟨k, hk₁, hk₂⟩ := exists_mem_Ioc_zpow (norm_pos_iff.mpr y.ne_zero) hb
  have ha : a ≠ 0 := norm_pos_iff.mp ha₀
  refine ⟨(Units.mk0 a ha) ^ (-(k + 1)), ?_⟩
  have hnorm : ‖((y * (((Units.mk0 a ha) ^ (-(k + 1))) ^ n)⁻¹ : Lˣ) : L)‖ =
      ‖(y : L)‖ / ((‖a‖ ^ n)⁻¹) ^ (k + 1) := by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_mul, norm_inv, norm_pow, norm_zpow]
    rw [div_eq_mul_inv, inv_zpow', ← zpow_natCast, ← zpow_natCast ‖a‖ n, ← zpow_mul,
      ← zpow_mul, mul_comm (-(k + 1))]
  have hpos : 0 < ((‖a‖ ^ n)⁻¹) ^ (k + 1) := zpow_pos hb₀ _
  rw [hnorm]
  refine ⟨?_, (div_le_one hpos).mpr hk₂⟩
  rw [le_div_iff₀ hpos, zpow_add_one₀ hb₀.ne', mul_comm ((‖a‖ ^ n)⁻¹ ^ k), ← mul_assoc,
    mul_inv_cancel₀ hc₀.ne', one_mul]
  exact hk₁.le

/-- If the closed unit ball is compact, then so is the annulus `c ≤ ‖z‖ ≤ 1` of units lying in
a subgroup `H` that contains all units of this annulus. -/
theorem isCompact_annulus (hB : IsCompact (closedBall (0 : L) 1)) (H : Subgroup Lˣ) {c : ℝ}
    (hc : 0 < c) (hH : ∀ z : Lˣ, c ≤ ‖(z : L)‖ → ‖(z : L)‖ ≤ 1 → z ∈ H) :
    IsCompact {z : H | c ≤ ‖((z : Lˣ) : L)‖ ∧ ‖((z : Lˣ) : L)‖ ≤ 1} := by
  have hi : Topology.IsInducing (fun z : H => ((z : Lˣ) : L)) :=
    Units.isEmbedding_val₀.isInducing.comp Topology.IsInducing.subtypeVal
  have hA : IsCompact {x : L | c ≤ ‖x‖ ∧ ‖x‖ ≤ 1} :=
    hB.of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      fun x hx => mem_closedBall_zero_iff.mpr hx.2
  refine (hi.isCompact_preimage_iff ?_).mpr hA
  intro x hx
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (hc.trans_le hx.1)
  exact ⟨⟨Units.mk0 x hx₀, hH _ hx.1 hx.2⟩, rfl⟩

end Field

variable (K : Type u) [Field K] [NumberField K]

omit [NumberField K] in
theorem exists_isCompact_infinite_remainders {n : ℕ} (hn : 0 < n)
    (w : NumberField.InfinitePlace K) :
    ∃ C : Set (InfiniteCompletion K w)ˣ, IsCompact C ∧
      ∀ y : (InfiniteCompletion K w)ˣ, ∃ s, y * (s ^ n)⁻¹ ∈ C := by
  have h2 : ‖(2 : InfiniteCompletion K w)‖ = 2 := by
    have hi := NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w
    rw [← hi.norm_map_of_map_zero (map_zero _), map_ofNat]
    exact RCLike.norm_two
  have ha₀ : 0 < ‖(2 : InfiniteCompletion K w)⁻¹‖ := by rw [norm_inv, h2]; norm_num
  have ha₁ : ‖(2 : InfiniteCompletion K w)⁻¹‖ < 1 := by rw [norm_inv, h2]; norm_num
  have hc := pow_pos ha₀ n
  have hC := isCompact_annulus (NormOneIdeleClass.isCompact_closedBall_infiniteCompletion K w 1)
    ⊤ hc fun _ _ _ => Subgroup.mem_top _
  refine ⟨Subtype.val '' {z : (⊤ : Subgroup (InfiniteCompletion K w)ˣ) |
      ‖(2 : InfiniteCompletion K w)⁻¹‖ ^ n ≤ ‖((z : (InfiniteCompletion K w)ˣ) :
        InfiniteCompletion K w)‖ ∧ ‖((z : (InfiniteCompletion K w)ˣ) :
          InfiniteCompletion K w)‖ ≤ 1}, hC.image continuous_subtype_val, fun y => ?_⟩
  obtain ⟨s, hs⟩ := exists_pow_remainder ha₀ ha₁ hn y
  exact ⟨s, ⟨_, Subgroup.mem_top _⟩, hs, rfl⟩

theorem exists_isCompact_finite_remainders (S : Finset (FinitePlace K)) {n : ℕ} (hn : 0 < n)
    (v : FinitePlace K) :
    ∃ C : Set (localFactor K S v), IsCompact C ∧
      ∀ y : localFactor K S v, ∃ s, y * (s ^ n)⁻¹ ∈ C := by
  classical
  have hB : IsCompact (closedBall (0 : FiniteCompletion K v) 1) := by
    convert isCompact_adicCompletionIntegers K v using 1
    ext x
    rw [mem_closedBall_zero_iff, SetLike.mem_coe, IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers,
      Valued.toNormedField.norm_le_one_iff]
  by_cases hv : v ∈ S
  · obtain ⟨a, ha⟩ := IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_surjective K v
      (WithZero.exp (-1))
    have ha₁ : ‖a‖ < 1 := by
      rw [Valued.toNormedField.norm_lt_one_iff, ha]
      exact WithZero.exp_lt_exp.mpr (by norm_num)
    have ha₀ : 0 < ‖a‖ := by
      refine norm_pos_iff.mpr fun h0 => ?_
      rw [h0, map_zero] at ha
      exact WithZero.zero_ne_coe ha
    have hc := pow_pos ha₀ n
    have hmem : ∀ z : (FiniteCompletion K v)ˣ, z ∈ localFactor K S v := fun z =>
      (mem_localFactor_iff K S v z).2 fun h => (h hv).elim
    refine ⟨_, isCompact_annulus hB (localFactor K S v) hc fun z _ _ => hmem z, fun y => ?_⟩
    obtain ⟨s, hs⟩ := exists_pow_remainder ha₀ ha₁ hn (y : (FiniteCompletion K v)ˣ)
    exact ⟨⟨s, hmem s⟩, hs⟩
  · have hmem : ∀ z : (FiniteCompletion K v)ˣ, 1 ≤ ‖(z : FiniteCompletion K v)‖ →
        ‖(z : FiniteCompletion K v)‖ ≤ 1 → z ∈ localFactor K S v := fun z h₁ h₂ =>
      (mem_localFactor_iff K S v z).2 fun _ =>
        (Valued.toNormedField.norm_eq_one_iff).1 (le_antisymm h₂ h₁)
    refine ⟨_, isCompact_annulus hB (localFactor K S v) one_pos hmem, fun y => ⟨1, ?_⟩⟩
    have hy : ‖((y : (FiniteCompletion K v)ˣ) : FiniteCompletion K v)‖ = 1 :=
      (Valued.toNormedField.norm_eq_one_iff).2 ((mem_localFactor_iff K S v y).1 y.2 hv)
    simp only [one_pow, inv_one, mul_one]
    exact ⟨hy.ge, hy.le⟩

/-- An idele whose coordinates have norm one at every finite place outside `S` is an `n`-th
power times an element of a fixed compact set of ideles. -/
theorem exists_isCompact_sUnit_power_remainders (S : Finset (FinitePlace K)) {n : ℕ}
    (hn : 0 < n) : ∃ C : Set (Ideles K), IsCompact C ∧ ∀ t : Ideles K,
      (∀ v ∉ S, ‖(finiteIdeleProjection K v t : FiniteCompletion K v)‖ = 1) →
        ∃ s q : Ideles K, q ∈ C ∧ t = s ^ n * q := by
  choose Ci hCi σi using exists_isCompact_infinite_remainders K hn
  choose Cf hCf σf using exists_isCompact_finite_remainders K S hn
  let e := ContinuousMulEquiv.piUnits (M := fun w : NumberField.InfinitePlace K =>
    InfiniteCompletion K w)
  refine ⟨assemble K S '' ((e.symm '' Set.pi univ Ci) ×ˢ Set.pi univ Cf),
    ((((isCompact_univ_pi hCi).image e.symm.continuous).prod (isCompact_univ_pi hCf)).image
      (continuous_assemble K S)), fun t ht => ?_⟩
  have htS : t ∈ sUnitIdeles K S := by
    refine mem_sUnitIdeles_iff.2 fun v hv => ?_
    exact (ideleExponent_eq_one_iff v t).2
      ((Valued.toNormedField.norm_eq_one_iff).1 (ht v hv))
  let x : model K S := fromSUnitIdeles K S ⟨t, htS⟩
  have hx : assemble K S x = t :=
    congrArg Subtype.val ((productEquiv K S).apply_symm_apply ⟨t, htS⟩)
  let σ : model K S :=
    (e.symm fun w => Classical.choose (σi w (e x.1 w)), fun v => Classical.choose (σf v (x.2 v)))
  refine ⟨assemble K S σ, assemble K S (x * (σ ^ n)⁻¹), ⟨_, ⟨?_, ?_⟩, rfl⟩, ?_⟩
  · refine ⟨e (x.1 * (σ.1 ^ n)⁻¹), fun w _ => ?_, e.symm_apply_apply _⟩
    simp only [map_mul, map_inv, map_pow, σ, e.apply_symm_apply, Pi.mul_apply, Pi.inv_apply,
      Pi.pow_apply]
    exact Classical.choose_spec (σi w (e x.1 w))
  · intro v _
    exact Classical.choose_spec (σf v (x.2 v))
  · rw [← map_pow, ← map_mul, mul_comm (σ ^ n), inv_mul_cancel_right, hx]
