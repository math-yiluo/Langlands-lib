import Langlands.Representation.RealReductive.CompactCentralizerLengthStatement
import Langlands.Representation.RealReductive.CartanLengthProduct
import Langlands.Representation.RealReductive.ParabolicLanglands
import Langlands.Representation.RealReductive.CompactSubgroupConjugateProof
import Langlands.Representation.RealReductive.CartanRegularCurve

noncomputable section
set_option autoImplicit false
open Langlands.LinearLieGroup Langlands.Shimura Topology Filter
namespace Langlands.RealReductive.RealReductiveGroup

universe u v
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "β" => involutionTraceForm R.dagger
local notation "U" => (fun g : G => (R.toUnits g : A))

private def traceSize (g : G) : ℝ := β (U g) (U g)
private def height (g : G) : ℝ := 1 + R.traceSize g + R.traceSize g⁻¹

private theorem continuous_traceSize : Continuous R.traceSize := by
  have h : Continuous U := Units.continuous_val.comp R.isEmbedding.continuous
  exact (β).toContinuousBilinearMap.continuous₂.comp (h.prodMk h)

private theorem continuous_height : Continuous R.height := by
  exact (continuous_const.add R.continuous_traceSize).add (R.continuous_traceSize.comp continuous_inv)

private theorem trace_nonneg (x : A) : 0 ≤ β x x := by
  by_cases hx : x = 0
  · simp [hx]
  exact (involutionTraceForm_self_pos R.dagger_isPositive hx).le

private theorem one_le_height (g : G) : 1 ≤ R.height g := by
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (R.trace_nonneg (U g)))
    (R.trace_nonneg (U g⁻¹))

private theorem height_eq (g : G) :
    R.height g = 1 + 4 * regularTrace A 1 + β (U g - U (R.cartan g)) (U g - U (R.cartan g)) := by
  have hc : U (R.cartan g) = R.dagger (U g⁻¹) := by
    simp only [toUnits_cartan, cartanUnits_val, map_inv]
  have he : β (U g) (U (R.cartan g)) = regularTrace A 1 + regularTrace A 1 := by
    rw [involutionTraceForm_apply, hc, ← R.dagger.apply_mul, R.dagger.apply_apply]
    simp [← Units.val_mul]
  have hh : β (U (R.cartan g)) (U (R.cartan g)) = R.traceSize g⁻¹ := by
    rw [hc, ParabolicPair.involutionTraceForm_dagger R, R.dagger.apply_apply]
    rfl
  simp only [map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_comm R.dagger (U (R.cartan g)) (U g), he, hh]
  unfold height traceSize
  ring

private theorem height_lt {g h : G} (hg : g ∈ R.maximalCompact) (hh : h ∉ R.maximalCompact) :
    R.height g < R.height h := by
  rw [height_eq, height_eq, (R.mem_maximalCompact g).mp hg, sub_self, map_zero,
    add_zero]
  refine lt_add_of_pos_right _ (involutionTraceForm_self_pos R.dagger_isPositive ?_)
  exact fun he => hh ((R.mem_maximalCompact h).mpr (R.toUnits_injective
    (Units.ext (sub_eq_zero.mp he).symm)))

open private dagger_exp_toUnits from Langlands.Representation.RealReductive.CartanDecompositionProof

private theorem height_step (a g : G) (ha : R.dagger.units (R.toUnits a) = R.toUnits a)
    (t : ℝ) :
    0 ≤ R.height (a⁻¹ * (a⁻¹ * g * a) * a) - 2*t*R.height (a⁻¹ * g * a) + t^2*R.height g := by
  have hd : R.dagger (U a) = U a := congrArg Units.val ha
  have hi : R.dagger (U a⁻¹) = U a⁻¹ := by
    change (R.dagger.units (R.toUnits a⁻¹)).val = U a⁻¹
    simp only [map_inv, R.dagger.units_inv, ha]
  have aux (b : G) : 0 ≤ R.traceSize (a⁻¹ * (a⁻¹ * b * a) * a) -
      2*t*R.traceSize (a⁻¹ * b * a) + t^2*R.traceSize b := by
    let c := a⁻¹ * b * a
    have he : β (U (a⁻¹ * c * a)) (U b) = β (U c) (U c) := by
      simp only [map_mul, Units.val_mul, involutionTraceForm_mul_right R.dagger (U a), hd,
        involutionTraceForm_mul_left R.dagger (U a⁻¹), hi]
      simp only [c, map_mul, Units.val_mul, mul_assoc]
    have h := R.trace_nonneg (U (a⁻¹ * c * a) - t • U b)
    simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    rw [involutionTraceForm_comm R.dagger (U b) (U (a⁻¹ * c * a)), he] at h
    unfold traceSize
    dsimp only [c] at h
    linarith
  simp only [height, mul_inv_rev, inv_inv, mul_assoc] at *
  linarith [aux g, aux g⁻¹, sq_nonneg (1-t)]

private theorem height_growth (a g : G) (ha : R.dagger.units (R.toUnits a) = R.toUnits a)
    {t : ℝ} (ht : 1 < t) (h : t * R.height g < R.height (a⁻¹ * g * a)) (n : ℕ) :
    t^n ≤ R.height ((a^n)⁻¹ * g * a^n) := by
  have ht0 : 0 < t := by linarith
  let f (i : ℕ) := (a^i)⁻¹ * g * a^i
  have hs (i : ℕ) : f (i+1) = a⁻¹ * f i * a := by
    simp only [f, pow_succ, mul_inv_rev, mul_assoc]
  suffices t^n ≤ R.height (f n) ∧ t * R.height (f n) ≤ R.height (f (n+1)) from this.1
  induction n with
  | zero => simpa [f] using And.intro (R.one_le_height g) h.le
  | succ n ih =>
    constructor
    · rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih.1 ht0.le).trans ih.2
    · have hstep := R.height_step a (f n) ha t
      rw [← hs, ← hs] at hstep
      linarith [mul_le_mul_of_nonneg_left ih.2 ht0.le]

local notation "E" => (fun X : R.pSpace => R.exp (X : R.lieAlgebra))
local notation "L" => (fun X : R.pSpace => R.cartanLength (E X))

open private exp_smul_mul_exp_smul from Langlands.Representation.RealReductive.CartanRegularCurve

private theorem polar_pow (X : R.pSpace) (n : ℕ) : (E X)^n = E ((n : ℝ) • X) := by
  change (E X)^n = R.exp ((n : ℝ) • (X : R.lieAlgebra))
  induction n with
  | zero => simp [R.exp_zero]
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ, ← exp_smul_mul_exp_smul, one_smul]

private theorem polar_smul (t : ℝ) (ht : 0 ≤ t) (X : R.pSpace) : L (t • X) = t * L X := by
  dsimp only
  rw [cartanLength_exp_eq_sqrt_traceForm, cartanLength_exp_eq_sqrt_traceForm]
  simp only [SetLike.val_smul, map_smul,
    LinearMap.smul_apply, smul_eq_mul]
  rw [show t * (t * β (X : R.lieAlgebra) (X : R.lieAlgebra)) / 2 =
      (t * t) * (β (X : R.lieAlgebra) (X : R.lieAlgebra) / 2) by ring,
    Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]

private theorem polar_length (k : R.maximalCompact) (X : R.pSpace) (n : ℕ) :
    R.cartanLength ((k : G) * (E X)^n) = (n : ℝ) * L X := by
  rw [polar_pow, ← polar_smul R _ (Nat.cast_nonneg n)]
  simpa using R.cartanLength_mul_exp_mul k 1 ((n : ℝ) • X)

private theorem polar_continuous : Continuous E := R.continuous_exp.comp continuous_subtype_val

private theorem polar_compact : IsCompact {X : R.pSpace | L X ≤ 2} := by
  let : ProperSpace R.pSpace := FiniteDimensional.proper ℝ _
  obtain ⟨C, hC, h⟩ := R.exists_norm_le_mul_cartanLength_exp
    (ContinuousLinearMap.id ℝ R.pSpace) (fun _ _ h => h)
  apply (isCompact_closedBall (0 : R.pSpace) (C * 2)).of_isClosed_subset
    (isClosed_le (R.continuous_cartanLength_of_traceForm.comp R.polar_continuous) continuous_const)
  intro X hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (h X).trans (mul_le_mul_of_nonneg_left hx hC.le)

private theorem centralizer_into_compact {y k : G}
    (hy : ∀ b : G, y * b = b * y → k⁻¹ * b * k ∈ R.maximalCompact) :
    ∀ b : G, (k⁻¹ * y * k) * b = b * (k⁻¹ * y * k) → b ∈ R.maximalCompact := by
  intro b h
  have h' : y * (k * b * k⁻¹) = k * b * k⁻¹ * y := by
    calc
      _ = k * ((k⁻¹ * y * k) * b) * k⁻¹ := by group
      _ = _ := by rw [h]; group
  simpa [mul_assoc] using hy _ h'

private theorem polar_strict {g : G} (hg : ∀ b : G, g * b = b * g → b ∈ R.maximalCompact)
    (X : R.pSpace) (hX : 1 ≤ L X) : R.height g < R.height ((E X)⁻¹ * g * E X) := by
  let a := E X
  have hgK := hg g rfl
  have ha : R.cartan a = a⁻¹ := by
    apply R.toUnits_injective
    rw [toUnits_cartan, cartanUnits_apply, map_inv, dagger_exp_toUnits R X]
  apply R.height_lt hgK
  intro h
  have hc : a * g * a⁻¹ = a⁻¹ * g * a := by
    change R.cartan (a⁻¹ * g * a) = a⁻¹ * g * a at h
    rwa [map_mul, map_mul, map_inv, ha, inv_inv, (R.mem_maximalCompact g).mp hgK] at h
  have hs : g * (a*a) = a*a * g := by
    calc
      _ = a * (a⁻¹ * g * a) * a := by group
      _ = _ := by rw [← hc]; group
  have hsK := (R.mem_maximalCompact _).mp (hg _ hs)
  rw [map_mul, ha] at hsK
  have he : a ^ 4 = 1 := by
    calc
      _ = (a*a) * (a*a) := by simp [pow_succ, mul_assoc]
      _ = 1 := by nth_rw 1 [← hsK]; group
  have hlen := R.polar_length 1 X 4
  rw [he, Subgroup.coe_one, one_mul] at hlen
  have hz : R.cartanLength 1 = 0 := by
    simpa [R.exp_zero] using R.polar_smul 0 le_rfl (0 : R.pSpace)
  norm_num [hz] at hlen
  linarith

private theorem uniform_step {y : G} (hy : ∀ b : G, y * b = b * y → b ∈ R.maximalCompact) :
    ∃ t : ℝ, 1 < t ∧ ∀ᶠ z in 𝓝 y, ∀ k ∈ R.maximalCompact, ∀ X : R.pSpace,
      1 ≤ L X → L X ≤ 2 → t * R.height (k⁻¹ * z * k) <
        R.height ((E X)⁻¹ * (k⁻¹ * z * k) * E X) := by
  let S := {X : R.pSpace | L X ≤ 2} ∩ {X : R.pSpace | 1 ≤ L X}
  have hS : IsCompact S := R.polar_compact.inter_right
    (isClosed_le continuous_const (R.continuous_cartanLength_of_traceForm.comp R.polar_continuous))
  let b (p : (G × R.pSpace) × G × ℝ) := p.1.1⁻¹ * p.2.1 * p.1.1
  let a (p : (G × R.pSpace) × G × ℝ) := E p.1.2
  have hb : Continuous b := by unfold b; fun_prop
  have ha : Continuous a := R.polar_continuous.comp (continuous_snd.comp continuous_fst)
  have ho := isOpen_lt ((continuous_snd.comp continuous_snd).mul (R.continuous_height.comp hb))
    (R.continuous_height.comp ((ha.inv.mul hb).mul ha))
  obtain ⟨u, v, -, hv, hu, hv1, huv⟩ := generalized_tube_lemma
    (R.isCompact_maximalCompact.prod hS) (isCompact_singleton (x := (y, (1 : ℝ)))) ho (by
      rintro ⟨⟨k,X⟩, q⟩ ⟨⟨hk, hX⟩, hq⟩
      simp only [Set.mem_singleton_iff] at hq
      subst q
      have hky := R.centralizer_into_compact (y := y) (k := k) (fun d hd =>
        R.maximalCompact.mul_mem (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem hk)
          (hy d hd)) hk)
      simpa [a, b] using R.polar_strict hky X hX.2)
  have hv' := hv.mem_nhds (hv1 (Set.mem_singleton _))
  rw [nhds_prod_eq] at hv'
  obtain ⟨s, hs, w, hw, hsw⟩ := mem_prod_iff.mp hv'
  obtain ⟨t, htw, ht⟩ := Filter.nonempty_of_mem (inter_mem
    (mem_nhdsWithin_of_mem_nhds hw : w ∈ 𝓝[>] (1 : ℝ)) self_mem_nhdsWithin)
  refine ⟨t, ht, ?_⟩
  filter_upwards [hs] with z hz
  intro k hk X h1 h2
  exact huv (Set.mk_mem_prod (hu (Set.mk_mem_prod hk (show X ∈ S from ⟨h2,h1⟩)))
    (hsw (Set.mk_mem_prod hz htw)))

private theorem polar_steps (g : G) :
    ∃ (k : R.maximalCompact) (X : R.pSpace) (n : ℕ), g = (k : G) * (E X)^n ∧
      L X ≤ 2 ∧ (n : ℝ) ≤ 1 + R.cartanLength g ∧
      (1 ≤ R.cartanLength g → 1 ≤ L X ∧ R.cartanLength g ≤ 2 * n) := by
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨k, Z⟩, h⟩ := e.surjective g
  rw [he, cartanMap_apply] at h
  have hL : L Z = R.cartanLength g := by
    rw [← h]
    simpa using (R.cartanLength_mul_exp_mul k 1 Z).symm
  by_cases hg : 1 ≤ R.cartanLength g
  · let n := ⌊R.cartanLength g⌋₊
    have hn : (n : ℝ) ≤ R.cartanLength g := Nat.floor_le (R.cartanLength_nonneg g)
    have hm : R.cartanLength g < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hp : (0 : ℝ) < n := by linarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hp : 0 < n)
    have h2 : R.cartanLength g ≤ 2 * n := by linarith
    let X := (n : ℝ)⁻¹ • Z
    have hX : L X = (n : ℝ)⁻¹ * R.cartanLength g := by
      rw [← hL]; exact R.polar_smul _ (inv_nonneg.mpr hp.le) Z
    refine ⟨k, X, n, ?_, ?_, by linarith, fun _ => ⟨?_, h2⟩⟩
    · rw [polar_pow, show (n : ℝ) • X = Z from smul_inv_smul₀ hp.ne' Z]
      exact h.symm
    · rw [hX, inv_mul_le_iff₀ hp]; linarith
    · rw [hX, le_inv_mul_iff₀ hp]; linarith
  · refine ⟨k, Z, 1, by rw [pow_one]; exact h.symm, by linarith, ?_, fun h => (hg h).elim⟩
    simpa using R.cartanLength_nonneg g

private theorem norm_steps : ∃ M : ℝ, 1 < M ∧ (∀ a : A, ‖a‖ ≤ 1 → β a a ≤ M) ∧
    ∀ g : G, ∃ n : ℕ, (n : ℝ) ≤ 1 + R.cartanLength g ∧
      ‖U g‖ ≤ M^(n+1) ∧ ‖U g⁻¹‖ ≤ M^(n+1) := by
  have hc : Continuous U := Units.continuous_val.comp R.isEmbedding.continuous
  let S := (R.maximalCompact : Set G) ∪ E '' {X : R.pSpace | L X ≤ 2}
  have hs : IsCompact S := R.isCompact_maximalCompact.union (R.polar_compact.image R.polar_continuous)
  obtain ⟨B,hB⟩ := hs.bddAbove_image (hc.norm.add (hc.comp continuous_inv).norm).continuousOn
  let : ProperSpace A := FiniteDimensional.proper ℝ _
  have hf : Continuous (fun x : A => β x x) :=
    (β).toContinuousBilinearMap.continuous₂.comp (continuous_id.prodMk continuous_id)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : A) 1).bddAbove_image hf.continuousOn
  let M := max 2 (max B C)
  have hM : 1 < M := lt_of_lt_of_le one_lt_two (le_max_left ..)
  have hp : 0 < M := by linarith
  have hU (a : G) (ha : a ∈ S) : ‖U a‖ ≤ M ∧ ‖U a⁻¹‖ ≤ M := by
    have h : ‖U a‖ + ‖U a⁻¹‖ ≤ B := hB ⟨a, ha, rfl⟩
    have h' : B ≤ M := (le_max_left ..).trans (le_max_right ..)
    constructor <;> linarith [norm_nonneg (U a), norm_nonneg (U a⁻¹)]
  refine ⟨M, hM, ?_, fun g => ?_⟩
  · intro a ha
    exact (hC ⟨a, by simpa [Metric.mem_closedBall] using ha, rfl⟩).trans
      ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨k, X, n, rfl, hX, hn, -⟩ := R.polar_steps g
  refine ⟨n, hn, ?_⟩
  have hk := hU k (.inl k.property)
  have ha := hU (E X) (.inr ⟨X,hX,rfl⟩)
  clear hn
  induction n with
  | zero => simpa using hk
  | succ n ih =>
    rw [pow_succ (E X), ← mul_assoc, mul_inv_rev, pow_succ M (n+1)]
    constructor
    · simp only [map_mul, Units.val_mul] at ih ⊢
      exact (norm_mul_le _ _).trans (mul_le_mul ih.1 ha.1 (norm_nonneg _) (by positivity))
    · rw [mul_comm (M^(n+1))]
      simp only [map_mul, Units.val_mul] at ih ⊢
      exact (norm_mul_le _ _).trans (mul_le_mul ha.2 ih.2 (norm_nonneg _) hp.le)

private theorem log_height_bound : ∃ D : ℝ, 0 < D ∧ ∀ g : G,
    Real.log (R.height g) ≤ D * (1 + R.cartanLength g) := by
  obtain ⟨M, hM, hβ, h⟩ := R.norm_steps
  have hp : 0 < M := by linarith
  have hl := Real.log_pos hM
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨Real.log 3 + 5 * Real.log M, by positivity, fun g => ?_⟩
  obtain ⟨n, hn, hu, hi⟩ := h g
  have ht (a : G) (ha : ‖U a‖ ≤ M^(n+1)) : R.traceSize a ≤ M^(2*n+3) := by
    have hm : 0 < M^(n+1) := by positivity
    have hb := hβ ((M^(n+1))⁻¹ • U a) (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hm, mul_one]
      exact ha)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hb
    rw [inv_mul_le_iff₀ hm, inv_mul_le_iff₀ hm] at hb
    rw [show 2*n+3 = (n+1)+((n+1)+1) by omega, pow_add, pow_add, pow_one]
    exact hb
  have hh : R.height g ≤ 3 * M^(2*n+3) := by
    unfold height
    linarith [ht g hu, ht g⁻¹ hi, one_le_pow₀ hM.le (n := 2*n+3)]
  apply (Real.log_le_log (zero_lt_one.trans_le (R.one_le_height g)) hh).trans
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  push_cast
  have hg := R.cartanLength_nonneg g
  linarith [mul_nonneg h3.le hg, mul_nonneg hl.le hg, mul_le_mul_of_nonneg_right hn hl.le]

private theorem length_near_compact {y : G} (hy : ∀ b : G, y * b = b * y → b ∈ R.maximalCompact) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 y, ∀ x : G,
      R.cartanLength x ≤ B * (1 + R.cartanLength (x⁻¹ * z * x)) := by
  obtain ⟨t, ht, hu⟩ := R.uniform_step hy
  obtain ⟨D, hD, h⟩ := R.log_height_bound
  have hl := Real.log_pos ht
  refine ⟨max 1 (2 * D / Real.log t), zero_lt_one.trans_le (le_max_left ..), ?_⟩
  filter_upwards [hu] with z hz
  intro x
  have hn := R.cartanLength_nonneg (x⁻¹ * z * x)
  by_cases hx : 1 ≤ R.cartanLength x
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
    rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    obtain ⟨k,X,n,hxk,h2,-,hh⟩ := R.polar_steps x
    obtain ⟨h1,hx2⟩ := hh hx
    have hb : t^n ≤ R.height (x⁻¹ * z * x) := by
      rw [hxk, mul_inv_rev, show ((E X)^n)⁻¹ * (k : G)⁻¹ * z * ((k : G) * (E X)^n) =
          ((E X)^n)⁻¹ * ((k : G)⁻¹ * z * k) * (E X)^n by simp only [mul_assoc]]
      exact R.height_growth _ _ (dagger_exp_toUnits R X) ht (hz k k.property X h1 h2) n
    have hg := (Real.log_le_log (pow_pos (zero_lt_one.trans ht) n) hb).trans (h _)
    rw [Real.log_pow] at hg
    linarith [mul_le_mul_of_nonneg_right hx2 hl.le]
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith))
    linarith

private theorem length_near {y : G}
    (hy : IsCompact (Subgroup.centralizer ({y} : Set G) : Set G)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ z in 𝓝 y, ∀ x : G,
      R.cartanLength x ≤ B * (1 + R.cartanLength (x⁻¹ * z * x)) := by
  obtain ⟨k,hk⟩ := compactSubgroupConjugate R _ hy
  have hc := R.centralizer_into_compact (y := y) (k := k) (fun b hb => hk b
    (Subgroup.mem_centralizer_iff.mpr (by simpa using hb)))
  obtain ⟨B,hB,hu⟩ := R.length_near_compact hc
  obtain ⟨D,hD,hm⟩ := R.exists_cartanLength_mul_le
  have hn := R.cartanLength_nonneg k
  refine ⟨D * (R.cartanLength k + B), by positivity, ?_⟩
  have he : Continuous (fun z : G => k⁻¹ * z * k) := by fun_prop
  filter_upwards [(he.tendsto y).eventually hu] with z hz
  intro x
  have h := hz (k⁻¹ * x)
  change R.cartanLength (k⁻¹ * x) ≤ B * (1 + R.cartanLength
    ((k⁻¹ * x)⁻¹ * (k⁻¹ * z * k) * (k⁻¹ * x))) at h
  rw [show (k⁻¹ * x)⁻¹ * (k⁻¹ * z * k) * (k⁻¹ * x) = x⁻¹ * z * x by group] at h
  have h' := hm k (k⁻¹ * x)
  rw [mul_inv_cancel_left] at h'
  apply h'.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hD.le
  linarith [mul_nonneg hn (R.cartanLength_nonneg (x⁻¹ * z * x))]

end Langlands.RealReductive.RealReductiveGroup

namespace Langlands.RealReductive

/-- Uniform linear control of conjugators on compact families with compact centralizers. -/
theorem compactCentralizerLength {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G) : CompactCentralizerLengthStatement R := by
  intro C hC hy
  refine hC.induction_on (p := fun s => ∃ B : ℝ, 0 < B ∧ ∀ y ∈ s, ∀ x : G,
    R.cartanLength x ≤ B * (1 + R.cartanLength (x⁻¹ * y * x))) ?_ ?_ ?_ ?_
  · exact ⟨1, zero_lt_one, fun _ h => h.elim⟩
  · rintro s t hst ⟨B,hB,h⟩
    exact ⟨B,hB,fun y h' => h y (hst h')⟩
  · rintro s t ⟨B,hB,h⟩ ⟨D,hD,h'⟩
    refine ⟨max B D, hB.trans_le (le_max_left ..), fun y hy' x => ?_⟩
    have hp := R.cartanLength_nonneg (x⁻¹ * y * x)
    rcases hy' with hys | hyt
    · exact (h y hys x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by linarith))
    · exact (h' y hyt x).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by linarith))
  · intro y h
    obtain ⟨B,hB,hu⟩ := R.length_near (hy y h)
    exact ⟨_, mem_nhdsWithin_of_mem_nhds hu, B, hB, fun _ h' => h'⟩

end Langlands.RealReductive
