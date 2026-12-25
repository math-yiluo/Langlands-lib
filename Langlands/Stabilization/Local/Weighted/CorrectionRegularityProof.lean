import Langlands.Stabilization.Local.Weighted.CorrectionLimitStatement
import Langlands.LocalField.CharZeroPadicRealization
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Roots

/-! # Cancellation of the common singularity in the comparison family

Proof of `CorrectionRegularity`, the local constancy statement behind
Mœglin–Waldspurger, II.1.5, pp. 195–196. The power formula for `rootBase` comes from
geometric sums and the local constancy of the absolute value at nonzero points. An
explicit sequence of torus points shows that the filter off the root walls is
nontrivial. On a chamber, the restricted roots split into full sets of positive
multiples, and the vanishing coefficient sums cancel the common logarithms. -/

noncomputable section
open Classical Filter Topology Langlands.GMFamily Langlands.LocalField
open Langlands.CharZeroLocalField Langlands.Endoscopy.Weighted.LogGerm
open scoped RealInnerProductSpace NNReal Polynomial

universe u v

namespace Langlands.Stabilization.Local.Weighted

section Absolute

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "A" => residueNormalizedAbsoluteValue F
local notation "p" => residueChar F

/-- Convergence in `F` is convergence of the residue-normalized distance to zero. -/
private lemma tendsto_abs_iff {X : Type*} {l : Filter X} {f : X → F} {x : F} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i => A (f i - x)) l (𝓝 0) := by
  obtain ⟨m, ht, hd, _⟩ := residueNormalizedMetric F
  have h := @tendsto_iff_dist_tendsto_zero F X m.toPseudoMetricSpace f l x
  rw [ht] at h
  simpa only [hd] using h

/-- The absolute value is locally constant at nonzero points. -/
private lemma abs_locally {x : F} (hx : x ≠ 0) : ∀ᶠ y in 𝓝 x, A y = A x := by
  have ht := tendsto_abs_iff.mp (tendsto_id (α := F) (x := 𝓝 x))
  have hna : IsNonarchimedean A := residueNormalizedAbsoluteValue_add_le_max F
  filter_upwards [ht.eventually (gt_mem_nhds ((A).pos hx))] with y hy
  simpa using hna.add_eq_left_of_lt (A).map_neg hy

/-- The residue characteristic has absolute value less than one. -/
private lemma abs_prime_lt : A (p : F) < 1 := by
  have hq : (1 : ℝ≥0) < (residueCardinality F : ℝ≥0) := by
    exact_mod_cast residueCardinality_gt_one F
  have h := (WithZeroMulInt.toNNReal_strictMono hq)
    ((IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).strictMono
      (valuation_residueChar_lt_one F))
  rw [map_one, map_one] at h
  exact NNReal.coe_lt_coe.mpr h

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `rootBase` is invariant under inversion. -/
private lemma rootBase_inv (B : AbsoluteValue F ℝ) (x : F) : rootBase B x⁻¹ = rootBase B x := by
  rw [rootBase, rootBase, inv_inv, ← B.map_neg, neg_sub]

variable [CharZero F]

/-- In characteristic zero the residue characteristic has positive absolute value. -/
private lemma abs_prime_pos : 0 < A (p : F) :=
  (A).pos (Nat.cast_ne_zero.mpr (residueChar_prime F).ne_zero)

/-- Near one, `|x^m - 1|_F = |m|_F |x - 1|_F`, by the geometric sum. -/
private lemma abs_pow_near_one (m : ℕ) :
    ∀ᶠ x in 𝓝 (1 : F), A (x ^ m - 1) = A (m : F) * A (x - 1) := by
  by_cases hm : m = 0
  · simp [hm]
  have hs : Tendsto (fun x : F => ∑ i ∈ Finset.range m, x ^ i) (𝓝 1) (𝓝 (m : F)) := by
    have hc : Continuous (fun x : F => ∑ i ∈ Finset.range m, x ^ i) := by fun_prop
    simpa using hc.tendsto 1
  filter_upwards [hs.eventually (abs_locally (Nat.cast_ne_zero.mpr hm))] with x hx
  rw [← geom_sum_mul, map_mul, hx]

/-- Near one, `|x^n - x^{-n}|_F = |n|_F |x - x^{-1}|_F`. -/
private lemma rootBase_pow (n : ℕ) :
    ∀ᶠ x in 𝓝 (1 : F), rootBase A (x ^ n) = A (n : F) * rootBase A x := by
  filter_upwards [abs_pow_near_one (F := F) (2 * n), abs_pow_near_one (F := F) 2,
    abs_locally (one_ne_zero (α := F))] with x h2n h2 hu
  rw [map_one] at hu
  have hx : x ≠ 0 := fun h => by simp [h] at hu
  have e1 : x ^ n - (x ^ n)⁻¹ = (x ^ (2 * n) - 1) * (x ^ n)⁻¹ := by
    field_simp
    ring
  have e2 : x - x⁻¹ = (x ^ 2 - 1) * x⁻¹ := by
    field_simp
  rw [rootBase, rootBase, e1, e2, map_mul, map_mul, map_inv₀, map_inv₀, map_pow, hu, h2n, h2,
    Nat.cast_mul, map_mul, one_pow, inv_one]
  ring

/-- The natural numbers `p^(k+1) + 1` tend to one in `F`. None of them is `±1`, so
their `rootBase` does not vanish. -/
private lemma exists_units_seq : ∃ u : ℕ → Fˣ, Tendsto u atTop (𝓝 1) ∧
    ∀ k, rootBase A (u k : F) ≠ 0 := by
  have hN : ∀ k : ℕ, ((p ^ (k + 1) + 1 : ℕ) : F) ≠ 0 := fun k => Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun k => Units.mk0 _ (hN k), ?_, fun k => ?_⟩
  · apply Units.isEmbedding_val₀.isInducing.tendsto_nhds_iff.mpr
    apply tendsto_abs_iff.mpr
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_prime_pos (F := F)).le
      (abs_prime_lt (F := F))).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun k => ?_
    simp [map_pow]
  · intro h0
    have hx := hN k
    have hz : ((p ^ (k + 1) + 1 : ℕ) : F) - ((p ^ (k + 1) + 1 : ℕ) : F)⁻¹ = 0 :=
      (A).eq_zero.mp h0
    have hsq : ((p ^ (k + 1) + 1 : ℕ) : F) ^ 2 = 1 := by
      field_simp at hz
      linear_combination hz
    have hsq' : (p ^ (k + 1) + 1) ^ 2 = 1 := by exact_mod_cast hsq
    have hp : 0 < p ^ (k + 1) := pow_pos (residueChar_prime F).pos _
    nlinarith

/-- Along a sequence of units tending to one with nonvanishing `rootBase`, the
`rootBase` of every nonzero power is eventually nonzero. -/
private lemma rootBase_zpow_seq {u : ℕ → Fˣ} (hu : Tendsto u atTop (𝓝 1))
    (hb : ∀ k, rootBase A (u k : F) ≠ 0) {K : ℤ} (hK : K ≠ 0) :
    ∀ᶠ k in atTop, rootBase A ((u k ^ K : Fˣ) : F) ≠ 0 := by
  have hu' : Tendsto (fun k => (u k : F)) atTop (𝓝 1) := (Units.continuous_val.tendsto 1).comp hu
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg K
  · have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hK rfl)
    filter_upwards [hu'.eventually (rootBase_pow n)] with k hk
    rw [zpow_natCast, Units.val_pow_eq_pow_val, hk]
    exact mul_ne_zero ((A).pos hn).ne' (hb k)
  · have hn : (n : F) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hK (by simp))
    filter_upwards [hu'.eventually (rootBase_pow n)] with k hk
    rw [zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val, rootBase_inv,
      Units.val_pow_eq_pow_val, hk]
    exact mul_ne_zero ((A).pos hn).ne' (hb k)

end Absolute

section Torus

variable {F : Type u} [Field F] {I : Type} [Fintype I]

/-- A multiple of a character evaluates to the power of its value. -/
private lemma eval_nsmul_pow (w : I → ℤ) (n : ℕ) (t : Torus F I) :
    eval (n • w) t = eval w t ^ n := by
  unfold eval
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

/-- A character evaluated on the powers `x^(m i)` is a power of `x`. -/
private lemma eval_powers (w m : I → ℤ) (x : Fˣ) :
    eval w (fun i => x ^ m i) = x ^ (∑ i, w i * m i) := by
  unfold eval
  change ∏ i ∈ Finset.univ, (x ^ m i) ^ w i = x ^ ∑ i ∈ Finset.univ, w i * m i
  generalize (Finset.univ : Finset I) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add, ih, ← zpow_mul, mul_comm (m i)]

variable [TopologicalSpace F] [IsTopologicalDivisionRing F]

/-- Character values tend to one at the identity of the torus. -/
private lemma tendsto_eval_one (w : I → ℤ) :
    Tendsto (fun t : Torus F I => (eval w t : F)) (𝓝 1) (𝓝 1) := by
  have hc : Continuous (fun t : Torus F I => (eval w t : F)) := by
    unfold eval
    exact Units.continuous_val.comp
      (continuous_finsetProd _ fun i _ => (continuous_apply i).zpow _)
  simpa [eval] using hc.tendsto 1

end Torus

/-- A finite set of nonzero integer vectors admits an integer vector pairing nontrivially
with each of them. -/
private lemma exists_generic {I : Type} [Fintype I] (V : Finset (I → ℤ))
    (hV : ∀ w ∈ V, w ≠ 0) : ∃ m : I → ℤ, ∀ w ∈ V, ∑ i, w i * m i ≠ 0 := by
  let e := Fintype.equivFin I
  let f : (I → ℤ) → ℤ[X] := fun w => ∑ i, Polynomial.C (w i) * Polynomial.X ^ (e i : ℕ)
  have hf : ∀ w ∈ V, f w ≠ 0 := by
    intro w hw h0
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hV w hw)
    apply hi
    have h := congrArg (fun P => P.coeff (e i : ℕ)) h0
    simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro j _ hj
      have hji : (e i : ℕ) ≠ e j := fun h' => hj (e.injective (Fin.ext h')).symm
      simp [hji]
    · simp
  have hP : (∏ w ∈ V, f w) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (∏ w ∈ V, f w).eval N ≠ 0 := by
    by_contra h
    exact hP (Polynomial.zero_of_eval_zero _ fun N => by_contra fun hN => h ⟨N, hN⟩)
  refine ⟨fun i => N ^ (e i : ℕ), fun w hw => ?_⟩
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at hN
  simpa [f, Polynomial.eval_finsetSum] using hN w hw

section Roots

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (a : Submodule ℝ E)

/-- Against a vector of `a`, a root and its restriction have the same inner product. -/
private lemma inner_restrictedRoot {h : E} (hh : h ∈ a) (γ : E) :
    ⟪((restrictedRoot a γ : a) : E), h⟫ = ⟪γ, h⟫ := by
  have hin := Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right (K := a) ⟨h, hh⟩ γ
  rw [Submodule.coe_inner] at hin
  exact hin

omit [FiniteDimensional ℝ E] in
/-- Positivity at a point is constant along positive multiples. -/
private lemma inner_nsmul_pos_iff (β : a) (h : E) {n : ℕ} (hn : 0 < n) :
    0 < ⟪((n • β : a) : E), h⟫ ↔ 0 < ⟪(β : E), h⟫ := by
  have e : ((n • β : a) : E) = (n : ℝ) • (β : E) := by
    rw [Nat.cast_smul_eq_nsmul]
    rfl
  rw [e, real_inner_smul_left]
  exact mul_pos_iff_of_pos_left (by exact_mod_cast hn)

/-- The restricted roots of the chamber of a point `h ∈ a` are the nonzero restricted
roots positive at `h`. -/
private lemma mem_restrictedRoots_posSet {R : Finset E} {h : E} (hh : h ∈ a) (δ : a) :
    δ ∈ restrictedRoots a (posSet R h) ↔
      δ ∈ (restrictedRoots a R).erase 0 ∧ 0 < ⟪(δ : E), h⟫ := by
  simp only [restrictedRoots, posSet, Finset.mem_image, Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨γ, ⟨hγ, hpos⟩, rfl⟩
    rw [inner_restrictedRoot a hh]
    refine ⟨⟨?_, γ, hγ, rfl⟩, hpos⟩
    intro h0
    rw [← inner_restrictedRoot a hh, h0] at hpos
    simp at hpos
  · rintro ⟨⟨-, γ, hγ, rfl⟩, hpos⟩
    rw [inner_restrictedRoot a hh] at hpos
    exact ⟨γ, ⟨hγ, hpos⟩, rfl⟩

/-- The restricted roots of a chamber are the union of the full sets of positive
multiples of the indivisible roots positive on the chamber. -/
private lemma restrictedRoots_posSet_eq {R : Finset E} {indiv : Finset a}
    (hsys : IndivisibleSystem ((restrictedRoots a R).erase 0) indiv) {h : E} (hh : h ∈ a) :
    restrictedRoots a (posSet R h) =
      (indiv.filter fun β : a => 0 < ⟪(β : E), h⟫).biUnion
        (positiveMultiples ((restrictedRoots a R).erase 0)) := by
  ext δ
  rw [mem_restrictedRoots_posSet a hh, Finset.mem_biUnion]
  constructor
  · rintro ⟨hδ, hpos⟩
    obtain ⟨β, ⟨hβ, hδβ⟩, -⟩ := hsys.2.2 δ hδ
    obtain ⟨-, n, hn, rfl⟩ := Finset.mem_filter.mp hδβ
    exact ⟨β, Finset.mem_filter.mpr ⟨hβ, (inner_nsmul_pos_iff a β h hn).mp hpos⟩, hδβ⟩
  · rintro ⟨β, hβ, hδβ⟩
    obtain ⟨hδ, n, hn, rfl⟩ := Finset.mem_filter.mp hδβ
    exact ⟨hδ, (inner_nsmul_pos_iff a β h hn).mpr (Finset.mem_filter.mp hβ).2⟩

omit [FiniteDimensional ℝ E] in
/-- The sets of positive multiples of distinct indivisible roots are disjoint. -/
private lemma pairwiseDisjoint_positiveMultiples {T indiv : Finset a}
    (hsys : IndivisibleSystem T indiv) (s : Finset a) (hs : s ⊆ indiv) :
    Set.PairwiseDisjoint (↑s) (positiveMultiples T) := by
  intro β₁ h₁ β₂ h₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro δ hδ₁ hδ₂
  have hδ : δ ∈ T := (Finset.mem_filter.mp hδ₁).1
  obtain ⟨β, -, huniq⟩ := hsys.2.2 δ hδ
  exact hne ((huniq β₁ ⟨hs h₁, hδ₁⟩).trans (huniq β₂ ⟨hs h₂, hδ₂⟩).symm)

end Roots

/-- Collect the factor `i` and the real casts in an exponent sum. -/
private lemma sum_exponent {ι : Type*} (S : Finset ι) (x y : ι → ℝ) :
    ∑ i ∈ S, (x i : ℂ) * (Complex.I * (y i : ℂ)) =
      Complex.I * ((∑ i ∈ S, x i * y i : ℝ) : ℂ) := by
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

section Comparison

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (a : Submodule ℝ E)

local notation "A" => residueNormalizedAbsoluteValue F

omit [FiniteDimensional ℝ E] in
/-- The multiplicity of a positive multiple of an indivisible root is well defined. -/
private lemma multiplicityBase_eq {T indiv : Finset a} (hsys : IndivisibleSystem T indiv)
    {β : a} (hβ : β ∈ indiv) {n : ℕ} (hn : 0 < n) (hδ : n • β ∈ T) :
    multiplicityBase a F indiv (n • β) = A (n : F) := by
  unfold multiplicityBase
  split_ifs with hex
  · obtain ⟨hn', α, hα, he⟩ := hex.choose_spec
    have hβ0 : β ≠ 0 := fun h0 => hsys.1 (h0 ▸ hsys.2.1 hβ)
    obtain ⟨γ, -, huniq⟩ := hsys.2.2 (n • β) hδ
    have h1 : β = α := (huniq β ⟨hβ, Finset.mem_filter.mpr ⟨hδ, n, hn, rfl⟩⟩).trans
      (huniq α ⟨hα, Finset.mem_filter.mpr ⟨hδ, hex.choose, hn', he⟩⟩).symm
    subst h1
    have hc : ((hex.choose : ℕ) : ℝ) = (n : ℝ) := by
      apply smul_left_injective ℝ hβ0
      change ((hex.choose : ℕ) : ℝ) • β = (n : ℝ) • β
      rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
      exact he.symm
    rw [show hex.choose = n by exact_mod_cast hc]
  · exact absurd ⟨n, hn, β, hβ, rfl⟩ hex

variable [CharZero F] {I : Type} [Fintype I]

/-- Near one, each root base factors as its multiplicity base times the base of the
indivisible root below it. -/
private lemma eventually_base_factor (R : Finset E) (indiv : Finset a) (χ : a → I → ℤ)
    (hsys : IndivisibleSystem ((restrictedRoots a R).erase 0) indiv)
    (hmult : ∀ α ∈ indiv, ∀ n : ℕ, 0 < n → n • α ∈ (restrictedRoots a R).erase 0 →
      χ (n • α) = n • χ α) :
    ∀ᶠ t in 𝓝 (1 : Torus F I), ∀ β ∈ indiv,
      ∀ δ ∈ positiveMultiples ((restrictedRoots a R).erase 0) β,
        perturbationBase a F χ t δ =
          multiplicityBase a F indiv δ * perturbationBase a F χ t β := by
  apply (eventually_all_finset indiv).mpr
  intro β hβ
  apply (eventually_all_finset _).mpr
  intro δ hδ
  obtain ⟨hδT, n, hn, rfl⟩ := Finset.mem_filter.mp hδ
  filter_upwards [(tendsto_eval_one (F := F) (χ β)).eventually (rootBase_pow n)] with t htn
  rw [multiplicityBase_eq a hsys hβ hn hδT, perturbationBase, perturbationBase,
    hmult β hβ n hn hδT, eval_nsmul_pow, Units.val_pow_eq_pow_val, htn]

/-- The chamber products agree once the root bases factor and the indivisible bases
do not vanish. -/
private lemma chamber_eq (R : Finset E) (indiv : Finset a) (χ : a → I → ℤ) (d : a → a)
    (hsys : IndivisibleSystem ((restrictedRoots a R).erase 0) indiv)
    (hsum : ∀ α ∈ indiv, ∑ δ ∈ positiveMultiples ((restrictedRoots a R).erase 0) α, d δ = 0)
    {t : Torus F I}
    (hfac : ∀ β ∈ indiv, ∀ δ ∈ positiveMultiples ((restrictedRoots a R).erase 0) β,
      perturbationBase a F χ t δ = multiplicityBase a F indiv δ * perturbationBase a F χ t β)
    (hwall : t ∈ offRootWalls R a F χ) {P : Finset E} (hP : P ∈ parabolics R a) :
    correctionFamily a d (perturbationBase a F χ t) P =
      correctionFamily a d (multiplicityBase a F indiv) P := by
  funext Λ
  obtain ⟨-, h, hh, rfl⟩ := Finset.mem_filter.mp hP
  simp only [correctionFamily, rootCorrection]
  rw [← Complex.exp_sum, ← Complex.exp_sum]
  congr 1
  have key : ∀ L : StrongDual ℝ a,
      ∑ δ ∈ restrictedRoots a (posSet R h), L (d δ) * Real.log (perturbationBase a F χ t δ) =
        ∑ δ ∈ restrictedRoots a (posSet R h),
          L (d δ) * Real.log (multiplicityBase a F indiv δ) := by
    intro L
    have hdisj := pairwiseDisjoint_positiveMultiples a hsys
      (indiv.filter fun β : a => 0 < ⟪(β : E), h⟫) (Finset.filter_subset _ _)
    rw [restrictedRoots_posSet_eq a hsys hh.1, Finset.sum_biUnion hdisj,
      Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun β hβ => ?_
    have hβi : β ∈ indiv := (Finset.mem_filter.mp hβ).1
    have hb : perturbationBase a F χ t β ≠ 0 := hwall β (hsys.2.1 hβi)
    have hinner : ∀ δ ∈ positiveMultiples ((restrictedRoots a R).erase 0) β,
        L (d δ) * Real.log (perturbationBase a F χ t δ) =
          L (d δ) * Real.log (multiplicityBase a F indiv δ) +
            L (d δ) * Real.log (perturbationBase a F χ t β) := by
      intro δ hδ
      obtain ⟨hδT, n, hn, rfl⟩ := Finset.mem_filter.mp hδ
      have hm : multiplicityBase a F indiv (n • β) ≠ 0 := by
        rw [multiplicityBase_eq a hsys hβi hn hδT]
        exact ((A).pos (Nat.cast_ne_zero.mpr hn.ne')).ne'
      rw [hfac β hβi _ hδ, Real.log_mul hm hb]
      ring
    rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
      hsum β hβi, map_zero, zero_mul, add_zero]
  refine (sum_exponent _ _ _).trans (Eq.trans ?_ (sum_exponent _ _ _).symm)
  exact congrArg (fun r : ℝ => Complex.I * (r : ℂ)) (key _)

/-- The filter at one off the root walls is nontrivial. -/
private lemma offRootWalls_neBot (R : Finset E) (χ : a → I → ℤ)
    (hχ : ∀ α ∈ (restrictedRoots a R).erase 0, χ α ≠ 0) :
    (𝓝[offRootWalls R a F χ] (1 : Torus F I)).NeBot := by
  obtain ⟨m, hm⟩ := exists_generic (((restrictedRoots a R).erase 0).image χ) (by
    intro w hw
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hw
    exact hχ α hα)
  obtain ⟨u, hu, hb⟩ := exists_units_seq (F := F)
  let t : ℕ → Torus F I := fun k i => u k ^ m i
  have ht : Tendsto t atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa using hu.zpow (m i)
  have hw : ∀ᶠ k in atTop, t k ∈ offRootWalls R a F χ := by
    simp only [offRootWalls, Set.mem_ofPred_eq]
    apply (eventually_all_finset _).mpr
    intro α hα
    filter_upwards [rootBase_zpow_seq hu hb (hm (χ α) (Finset.mem_image_of_mem χ hα))]
      with k hk
    simpa only [perturbationBase, t, eval_powers] using hk
  exact (tendsto_nhdsWithin_iff.mpr ⟨ht, hw⟩).neBot

end Comparison

/-- The restriction to a face only uses the values on chambers. -/
private lemma famRestrict_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {R : Finset E} {a : Submodule ℝ E}
    {c c' : Finset E → StrongDual ℝ a → ℂ} (h : ∀ P ∈ parabolics R a, c P = c' P)
    (Q : Finset E) : famRestrict R a c Q = famRestrict R a c' Q := by
  funext Λ
  unfold famRestrict
  split_ifs with hQ
  · rw [h _ hQ.choose_spec.1]
  · rfl

/-- **Cancellation of the common singularity** (MW II.1.5, pp. 195–196). -/
theorem correctionRegularity : CorrectionRegularity.{u, v} := by
  intro F _ _ _ _ _ A
  refine ⟨fun n _ => rootBase_pow n, ?_⟩
  intro I _ E _ _ _ R a indiv χ d T hsys hχ hmult hsum c c₁ l
  refine ⟨offRootWalls_neBot (F := F) a R χ hχ, ?_⟩
  filter_upwards [nhdsWithin_le_nhds (eventually_base_factor (F := F) a R indiv χ hsys hmult),
    self_mem_nhdsWithin] with t hfac hwall
  have hP : ∀ P ∈ parabolics R a, c t P = c₁ P :=
    fun P hP => chamber_eq a R indiv χ d hsys hsum hfac hwall hP
  refine ⟨hP, fun Q => ?_⟩
  have hd : dPrime R a (c t) Q = dPrime R a c₁ Q := by
    funext Λ
    unfold dPrime
    refine Finset.sum_congr rfl fun Q' _ => ?_
    rw [famRestrict_congr hP]
  exact ⟨hd, by simp only [comparisonPrime, hd]⟩

end Langlands.Stabilization.Local.Weighted
