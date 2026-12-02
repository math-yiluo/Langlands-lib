import Langlands.Automorphic.DivisionMemberGammaAverage
import Langlands.Automorphic.DivisionGammaOrderAtZero

/-! # Orders of gamma factors of unitary representations of a local division algebra

Let `K` be a nonarchimedean local field of characteristic `0` with absolute value normalized by the
residue cardinality `q`, `D` a central division algebra over `K` of reduced degree `n`, `ψ` a
nontrivial character of `K`, and `π` a unitary representation of `Dˣ`. Fix `m₁` such that
`ψ(τ(y x)) = 1` for `y ∈ lattice K D m₁` and `x ∈ lattice K D 0`.

Let `z ≠ 0` be fixed by a congruence subgroup and `gam ≠ 0` a gamma factor
(`IsSimpleGammaFactor`) for a set of functions containing the coefficient `x ↦ ⟪z, π(x) z⟫`.
Testing the functional equation on `Φ = 1_{1 + L} - 1_{a + L}` gives a Laurent polynomial
`Z(Φ, s, f)` with nonzero constant term `⟪z, z⟫ μ(L)` and a Laurent polynomial `Z(Φ̂, s, f̌)` whose
coefficients vanish from the exponent `m₁` on, so `orderAtZero gam ≥ 1 - m₁`
(`one_sub_le_orderAtZero`). If `z` lies in a `π`-invariant subspace without nonzero vectors fixed by
`unitLattice K D ℓ`, the coefficients of `Z(Φ̂, s, f̌)` vanish from `m₁ - ℓ - 1` on, and
`orderAtZero gam ≥ ℓ + 2 - m₁` (`le_orderAtZero_of_no_fixed`). -/

noncomputable section

open MeasureTheory Topology ValuativeRel Filter Polynomial
open scoped TensorProduct

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.HarmonicAnalysis Langlands.CentralDivision Langlands.RankinSelberg
open Langlands.Global.RankinSelbergGlobal.SchwartzBruhatProof (cosetIndicator)

universe u v

section OrderAtZero

/-- **A lower bound for the order at `0`.** If `|gam(q^(-t))| ≤ C |q^(-t)|^k` for all large real
`t`, then `orderAtZero gam ≥ k`. -/
theorem le_orderAtZero_of_norm_le {gam : RatFunc ℂ} (hgam : gam ≠ 0) {q : ℕ} (hq : 1 < q)
    (k : ℤ) (C : ℝ)
    (h : ∀ᶠ t : ℝ in atTop, ‖gam.eval (RingHom.id ℂ) (spectralPoint q (t : ℂ))‖ ≤
      C * ‖spectralPoint q (t : ℂ)‖ ^ k) :
    k ≤ orderAtZero gam := by
  obtain ⟨g, hgc, hg0, heq⟩ := exists_eval_eq_zpow_orderAtZero_mul hgam
  by_contra hlt
  push Not at hlt
  set d := orderAtZero gam with hd
  have hx := tendsto_spectralPoint_atTop hq
  have hx0 : ∀ t : ℝ, spectralPoint q (t : ℂ) ≠ 0 :=
    fun t => spectralPoint_ne_zero_of_pos (by omega) _
  have hg : Tendsto (fun t : ℝ => ‖g (spectralPoint q (t : ℂ))‖) atTop (𝓝 ‖g 0‖) :=
    ((hgc.tendsto.comp hx)).norm
  set e : ℕ := (k - d).toNat with he
  have he' : (e : ℤ) = k - d := by rw [he]; omega
  have he1 : e ≠ 0 := by omega
  have hsmall : Tendsto (fun t : ℝ => C * ‖spectralPoint q (t : ℂ)‖ ^ e) atTop (𝓝 0) := by
    have h1 := (hx.norm.pow e).const_mul C
    simpa [norm_zero, zero_pow he1] using h1
  have hle : ∀ᶠ t : ℝ in atTop, ‖g (spectralPoint q (t : ℂ))‖ ≤
      C * ‖spectralPoint q (t : ℂ)‖ ^ e := by
    filter_upwards [h] with t ht
    set x := spectralPoint q (t : ℂ)
    have hxn : 0 < ‖x‖ := norm_pos_iff.mpr (hx0 t)
    rw [heq x (hx0 t), norm_mul, norm_zpow] at ht
    have hk : ‖x‖ ^ k = ‖x‖ ^ d * ‖x‖ ^ e := by
      rw [← zpow_natCast, ← zpow_add₀ hxn.ne', he']
      ring_nf
    rw [hk] at ht
    have hpos : 0 < ‖x‖ ^ d := zpow_pos hxn d
    nlinarith
  have h0 : ‖g 0‖ ≤ 0 := le_of_tendsto_of_tendsto hg hsmall hle
  exact hg0 (norm_le_zero_iff.mp h0)

/-- The denominator of a rational function does not vanish at `q^(-t)` for all large real `t`. -/
theorem eventually_denom_eval_ne_zero (R : RatFunc ℂ) {q : ℕ} (hq : 1 < q) :
    ∀ᶠ t : ℝ in atTop, R.denom.eval (spectralPoint q (t : ℂ)) ≠ 0 := by
  have hfin : {t : ℝ | R.denom.eval (spectralPoint q (t : ℂ)) = 0}.Finite :=
    (finite_setOfPred_isRoot R.denom_ne_zero).preimage
      (spectralPoint_ofReal_injective hq).injOn
  exact atTop_le_cofinite hfin.compl_mem_cofinite

end OrderAtZero

section Laurent

/-- A finite Laurent sum whose coefficients vanish from the exponent `B` on is bounded by
`(∑ |b m|) |y|^(B - 1)` for `|y| ≥ 1`. -/
theorem norm_sum_le_of_vanish (I : Finset ℤ) (b : ℤ → ℂ) (B : ℤ) (hb : ∀ m ∈ I, B ≤ m → b m = 0)
    {y : ℂ} (hy : 1 ≤ ‖y‖) :
    ‖∑ m ∈ I, b m * y ^ m‖ ≤ (∑ m ∈ I, ‖b m‖) * ‖y‖ ^ (B - 1) := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, norm_zpow]
  by_cases hmB : B ≤ m
  · rw [hb m hm hmB, norm_zero, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ hy (by omega)) (norm_nonneg _)

end Laurent

section Core

variable {K D : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]
  [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (π : Representation ℂ Dˣ H)

omit [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D] in
/-- Where the test function is nonzero, `x` is a nonzero element of order `0` in `1 + L` or of
order `ordD a` in `a + L`. -/
theorem testFunction_ne_zero_cases {k : ℕ} {a : D} (ha0 : a ≠ 0) (hka : ordD K D a ≤ k) {x : D}
    (hx : testFunction K D k a x ≠ 0) :
    (x - 1 ∈ lattice K D ((k : ℤ) + 1) ∧ x ≠ 0 ∧ ordD K D x = 0) ∨
      (x - a ∈ lattice K D ((k : ℤ) + 1) ∧ x ≠ 0 ∧ ordD K D x = ordD K D a) := by
  rcases testFunction_ne_zero hx with h | h
  · have h' : x - 1 ∈ lattice K D (ordD K D (1 : D) + 1) := by
      rw [ordD_one]
      exact lattice_antitone (by omega) h
    have e : x = 1 + (x - 1) := by abel
    refine Or.inl ⟨h, ?_, ?_⟩
    · rw [e]; exact add_ne_zero_of_mem one_ne_zero h'
    · rw [e, ordD_add_of_mem one_ne_zero h', ordD_one]
  · have h' : x - a ∈ lattice K D (ordD K D a + 1) := lattice_antitone (by omega) h
    have e : x = a + (x - a) := by abel
    refine Or.inr ⟨h, ?_, ?_⟩
    · rw [e]; exact add_ne_zero_of_mem ha0 h'
    · rw [e, ordD_add_of_mem ha0 h']

/-- The shell integral of order `0` of the test function against the coefficient of a vector
fixed by `unitLattice K D k` is `⟪z, z⟫ μ(L)`. -/
theorem setIntegral_shell_zero_testFunction (q : ℕ) (μ : Measure D) [μ.IsAddHaarMeasure]
    {k : ℕ} {a : D} (ha1 : a ∈ lattice K D 1) {z : H}
    (hz : ∀ u ∈ unitLattice K D k, π u z = z) :
    ∫ x in shell K D 0, shellWeight (K := K) q (testFunction K D k a) (unitCoefficient π z z) x
      ∂μ = inner ℂ z z * (μ.real (lattice K D ((k : ℤ) + 1) : Set D) : ℂ) := by
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  set L := lattice K D ((k : ℤ) + 1)
  have hL1 : L ≤ lattice K D 1 := lattice_antitone (by omega)
  have h1 : (1 : D) ∉ lattice K D 1 := by
    rw [mem_lattice_iff_of_ne_zero one_ne_zero, ordD_one]
    omega
  have hpt : ∀ x ∈ shell K D 0, shellWeight (K := K) q (testFunction K D k a)
      (unitCoefficient π z z) x = cosetIndicator L 1 x * inner ℂ z z := by
    intro x hx
    obtain ⟨hx0, hord⟩ := mem_shell.mp hx
    simp only [shellWeight, hord, Int.cast_zero, neg_zero, zero_mul, Complex.cpow_zero, mul_one,
      testFunction]
    by_cases h1x : x - 1 ∈ L
    · have hxa : x - a ∉ L := by
        intro hxa
        have : (1 : D) ∈ lattice K D 1 := by
          have := sub_mem (sub_mem ha1 (hL1 (sub_mem h1x hxa))) (zero_mem (lattice K D 1))
          simpa using this
        exact h1 this
      rw [cosetIndicator_of_mem h1x, cosetIndicator_of_not_mem hxa, sub_zero, one_mul, one_mul]
      let u : Dˣ := Units.mk0 x hx0
      have hu : u ∈ unitLattice K D k := mem_unitLattice.mpr h1x
      have : unitCoefficient π z z x = inner ℂ z (π u z) := unitCoefficient_units π z z u
      rw [this, hz u hu]
    · have hxa : x - a ∉ L := by
        intro hxa
        have hx1 : x ∈ lattice K D 1 := by
          have := add_mem ha1 (hL1 hxa)
          simpa using this
        rw [mem_lattice_iff_of_ne_zero hx0, hord] at hx1
        omega
      rw [cosetIndicator_of_not_mem h1x, cosetIndicator_of_not_mem hxa]
      simp
  rw [setIntegral_congr_fun (measurableSet_shell (K := K) 0) hpt, integral_mul_const,
    setIntegral_eq_integral_of_forall_compl_eq_zero, integral_cosetIndicator μ L
      (isOpen_lattice (K := K) _) 1, mul_comm]
  intro x hx
  by_contra hne
  apply hx
  have h1x : x - 1 ∈ L := by
    by_contra h
    exact hne (cosetIndicator_of_not_mem h)
  have h' : x - 1 ∈ lattice K D (ordD K D (1 : D) + 1) := by
    rw [ordD_one]; exact hL1 h1x
  have e : x = 1 + (x - 1) := by abel
  refine mem_shell.mpr ⟨?_, ?_⟩
  · rw [e]; exact add_ne_zero_of_mem one_ne_zero h'
  · rw [e, ordD_add_of_mem one_ne_zero h', ordD_one]

/-- The shell coefficient of `Ψ f̌` is a multiple of `∫_{shell m} Ψ f̌`. -/
theorem setIntegral_shellWeight_eq (q : ℕ) (μ : Measure D) (Ψ g : D → ℂ) (m : ℤ) :
    ∫ x in shell K D m, shellWeight (K := K) q Ψ g x ∂μ =
      (∫ x in shell K D m, Ψ x * g x ∂μ) * (q : ℂ) ^ (-(m : ℂ) *
        (simpleZetaShift (CentralSimple.reducedDegree K D) - CentralSimple.reducedDegree K D)) := by
  rw [← integral_mul_const]
  refine setIntegral_congr_fun (measurableSet_shell (K := K) m) fun x hx => ?_
  simp only [shellWeight, (mem_shell.mp hx).2]

/-- **The core estimate.** Let `m₁` be such that `ψ(τ(y x)) = 1` for `y ∈ lattice K D m₁` and
`x ∈ lattice K D 0`, let `z ≠ 0` be fixed by `unitLattice K D k`, `a ≠ 0` in `lattice K D 1` of
order at most `k`, and `gam ≠ 0` a gamma factor, for the Haar measure `μ`, of a set containing the
coefficient `f = unitCoefficient π z z`. If the integrals of `Φ̂ f̌` over the shells of order at
least `B` vanish, for the test function `Φ = testFunction K D k a`, then
`orderAtZero gam ≥ 1 - B`. -/
theorem one_sub_le_orderAtZero_core [CharZero K] {q : ℕ} (hq : 1 < q) {absF : K → ℝ}
    (habs : IsNormalizedAbs q absF) (ψ : UnitaryAdditiveCharacter K) {m₁ : ℕ}
    (hm₁ : ∀ y ∈ lattice K D m₁, ∀ x ∈ lattice K D 0,
      traceBicharacter ψ (CentralSimple.reducedDegree K D) y x = 1)
    (μ : Measure D) [μ.IsAddHaarMeasure] {z : H} (hz0 : z ≠ 0) {k : ℕ}
    (hz : ∀ u ∈ unitLattice K D k, π u z = z) {a : D} (ha0 : a ≠ 0) (ha1 : a ∈ lattice K D 1)
    (hka : ordD K D a ≤ k) {C : Set (D → ℂ)} (hC : unitCoefficient π z z ∈ C)
    {gam : RatFunc ℂ} (hgam0 : gam ≠ 0)
    (hgam : IsSimpleGammaFactor q absF (CentralSimple.reducedDegree K D) ψ μ C gam) (B : ℤ)
    (hB : ∀ m : ℤ, B ≤ m → ∫ y in shell K D m,
      simpleFourier ψ (CentralSimple.reducedDegree K D) μ (testFunction K D k a) y *
        unitCoefficient π z z (Ring.inverse y) ∂μ = 0) :
    1 - B ≤ orderAtZero gam := by
  classical
  have : IsTopologicalRing D := IsModuleTopology.isTopologicalRing K D
  set n := CentralSimple.reducedDegree K D with hn
  have hn2 : Module.finrank K D = n ^ 2 := by
    rw [hn, CentralSimple.finrank_eq_reducedDegree_mul_self, sq]
  have hq0 : 0 < q := by omega
  set Φ := testFunction K D k a with hΦdef
  set f := unitCoefficient π z z with hfdef
  set Ψ := simpleFourier ψ n μ Φ with hΨdef
  set fc : D → ℂ := fun x => f (Ring.inverse x) with hfc
  have ha0' : a ∈ lattice K D 0 := lattice_antitone (by norm_num) ha1
  have hda : 1 ≤ ordD K D a := (mem_lattice_iff_of_ne_zero ha0).mp ha1
  -- the zeta integral of `Φ f`
  have hΦ0 : ∀ x ∈ lattice K D (ordD K D a + 1), Φ x = 0 := by
    intro x hx
    by_contra hne
    rcases testFunction_ne_zero_cases ha0 hka hne with ⟨_, hx0, hord⟩ | ⟨_, hx0, hord⟩
    · rw [mem_lattice_iff_of_ne_zero hx0] at hx; omega
    · rw [mem_lattice_iff_of_ne_zero hx0] at hx; omega
  have hintA : Integrable (shellWeight (K := K) q Φ f) μ :=
    integrable_of_mem_schwartzBruhat μ (shellWeight_mem_schwartzBruhat q
      (testFunction_mem_schwartzBruhat k a) hΦ0
      (fun x hx t ht => unitCoefficient_add π hz hx ht))
  set IA : Finset ℤ := {0, ordD K D a} with hIA
  have hIA' : ∀ x, Φ x * f x ≠ 0 → x ≠ 0 ∧ ordD K D x ∈ IA := by
    intro x hx
    rcases testFunction_ne_zero_cases ha0 hka (left_ne_zero_of_mul hx) with
      ⟨_, hx0, hord⟩ | ⟨_, hx0, hord⟩
    · exact ⟨hx0, by simp [IA, hord]⟩
    · exact ⟨hx0, by simp [IA, hord]⟩
  have hRA := hasShiftedSimpleZetaValue_of_shells (hq0) habs μ hintA IA hIA'
  -- the zeta integral of `Φ̂ f̌`
  have hΨSB : Ψ ∈ schwartzBruhatSubmodule D := simpleFourier_testFunction_mem μ ψ n hn2 k a
  have hΨ0 : ∀ y ∈ lattice K D m₁, Ψ y = 0 :=
    fun y hy => simpleFourier_testFunction_eq_zero μ ψ n ha0' (hm₁ y hy)
  obtain ⟨M', hM'⟩ := exists_lattice_superset (K := K) hΨSB.2
  set IB : Finset ℤ := Finset.Ico (-(M' : ℤ)) (m₁ : ℤ) with hIB
  have hintB : Integrable (shellWeight (K := K) q Ψ fc) μ :=
    integrable_of_mem_schwartzBruhat μ (shellWeight_mem_schwartzBruhat q hΨSB hΨ0
      (fun x hx t ht => unitCoefficient_inverse_add π hz hx ht))
  have hIB' : ∀ x, Ψ x * fc x ≠ 0 → x ≠ 0 ∧ ordD K D x ∈ IB := by
    intro x hx
    have hΨx : Ψ x ≠ 0 := left_ne_zero_of_mul hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      apply hx
      simp only [fc, f, Ring.inverse_zero, unitCoefficient_zero, mul_zero]
    refine ⟨hx0, Finset.mem_Ico.mpr ⟨?_, ?_⟩⟩
    · have h := hM' (subset_tsupport _ hΨx)
      rw [SetLike.mem_coe, mem_lattice_iff_of_ne_zero hx0] at h
      exact h
    · by_contra h
      push Not at h
      exact hΨx (hΨ0 x ((mem_lattice_iff_of_ne_zero hx0).mpr h))
  have hRB := hasShiftedSimpleZetaValue_of_shells hq0 habs μ hintB IB hIB'
  -- the functional equation
  have hFE := hgam (testSB K D k a) f hC _ _ hRA hRB
  -- coefficients
  set cA : ℤ → ℂ := fun m => ∫ x in shell K D m, shellWeight (K := K) q Φ f x ∂μ with hcA
  set cB : ℤ → ℂ := fun m => ∫ x in shell K D m, shellWeight (K := K) q Ψ fc x ∂μ with hcB
  have hc0 : cA 0 = inner ℂ z z * (μ.real (lattice K D ((k : ℤ) + 1) : Set D) : ℂ) :=
    setIntegral_shell_zero_testFunction π q μ ha1 hz
  have hc0ne : cA 0 ≠ 0 := by
    rw [hc0]
    refine mul_ne_zero (inner_self_ne_zero.mpr hz0) ?_
    have hpos : 0 < μ.real (lattice K D ((k : ℤ) + 1) : Set D) :=
      ENNReal.toReal_pos ((isOpen_lattice (K := K) _).measure_ne_zero μ ⟨0, zero_mem _⟩)
        (isCompact_lattice (K := K) _).measure_lt_top.ne
    exact_mod_cast hpos.ne'
  have hcB : ∀ m ∈ IB, B ≤ m → cB m = 0 := by
    intro m _ hm
    simp only [cB]
    rw [setIntegral_shellWeight_eq, hB m hm, zero_mul]
  -- evaluation of the two Laurent polynomials
  have hda0 : ordD K D a ≠ 0 := by omega
  have hevalA : ∀ t : ℝ, RatFunc.eval (RingHom.id ℂ) (spectralPoint q (t : ℂ))
      (laurentToRatFunc (shellLaurent (K := K) μ (shellWeight (K := K) q Φ f) IA)) =
        cA 0 + cA (ordD K D a) * spectralPoint q (t : ℂ) ^ (ordD K D a).toNat := by
    intro t
    have h := eval_laurentToRatFunc (spectralUnit hq0 (t : ℂ))
      (shellLaurent (K := K) μ (shellWeight (K := K) q Φ f) IA)
    rw [coe_spectralUnit] at h
    rw [h, laurentEval_shellLaurent, coe_spectralUnit, hIA,
      Finset.sum_pair (Ne.symm hda0), zpow_zero, mul_one, ← zpow_natCast,
      Int.toNat_of_nonneg (by omega)]
  have hevalB : ∀ t : ℝ, RatFunc.eval (RingHom.id ℂ) (spectralPoint q (1 - (t : ℂ)))
      (laurentToRatFunc (shellLaurent (K := K) μ (shellWeight (K := K) q Ψ fc) IB)) =
        ∑ m ∈ IB, cB m * spectralPoint q (1 - (t : ℂ)) ^ m := by
    intro t
    have h := eval_laurentToRatFunc (spectralUnit hq0 (1 - (t : ℂ)))
      (shellLaurent (K := K) μ (shellWeight (K := K) q Ψ fc) IB)
    rw [coe_spectralUnit] at h
    rw [h, laurentEval_shellLaurent, coe_spectralUnit]
  -- the limit of the first Laurent polynomial
  have hx := tendsto_spectralPoint_atTop hq
  have hlimA : Tendsto (fun t : ℝ => cA 0 + cA (ordD K D a) *
      spectralPoint q (t : ℂ) ^ (ordD K D a).toNat) atTop (𝓝 (cA 0)) := by
    have h1 := ((hx.pow (ordD K D a).toNat).const_mul (cA (ordD K D a))).const_add (cA 0)
    have h2 : (ordD K D a).toNat ≠ 0 := by omega
    simpa [zero_pow h2] using h1
  have hlow : ∀ᶠ t : ℝ in atTop, ‖cA 0‖ / 2 ≤ ‖cA 0 + cA (ordD K D a) *
      spectralPoint q (t : ℂ) ^ (ordD K D a).toNat‖ := by
    have h := hlimA.norm
    exact h.eventually (Ici_mem_nhds (by linarith [norm_pos_iff.mpr hc0ne]))
  have hsmallx : ∀ᶠ t : ℝ in atTop, ‖spectralPoint q (t : ℂ)‖ ≤ (q : ℝ)⁻¹ := by
    have hqinv : (0 : ℝ) < (q : ℝ)⁻¹ := by positivity
    exact (hx.norm.eventually (Iic_mem_nhds (by simpa using hqinv)))
  -- the estimate
  set S : ℝ := ∑ m ∈ IB, ‖cB m‖
  refine le_orderAtZero_of_norm_le hgam0 hq (1 - B) (2 * S * (q : ℝ) ^ (1 - B) / ‖cA 0‖) ?_
  filter_upwards [eventually_denom_eval_ne_zero gam hq, hlow, hsmallx] with t hden hlo hsm
  set x := spectralPoint q (t : ℂ) with hxdef
  have hx0 : x ≠ 0 := spectralPoint_ne_zero_of_pos hq0 _
  have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hy : spectralPoint q (1 - (t : ℂ)) = (q : ℂ)⁻¹ * x⁻¹ := spectralPoint_sub_one_sub hq0 _
  have hyn : ‖spectralPoint q (1 - (t : ℂ))‖ = (q : ℝ)⁻¹ * ‖x‖⁻¹ := by
    rw [hy, norm_mul, norm_inv, norm_inv, Complex.norm_natCast]
  have hy1 : 1 ≤ ‖spectralPoint q (1 - (t : ℂ))‖ := by
    rw [hyn]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq0
    rw [← mul_inv, one_le_inv₀ (by positivity)]
    calc (q : ℝ) * ‖x‖ ≤ (q : ℝ) * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hsm hqpos.le
      _ = 1 := mul_inv_cancel₀ hqpos.ne'
  have hFEt := hFE (t : ℂ) (laurentToRatFunc_regular (spectralUnit hq0 _) _)
    (laurentToRatFunc_regular (spectralUnit hq0 _) _) hden
  rw [pow_zero, one_mul, hevalB, hevalA] at hFEt
  have hbound := norm_sum_le_of_vanish IB cB B hcB hy1
  rw [hFEt, norm_mul] at hbound
  have hApos : 0 < ‖cA 0‖ / 2 := by linarith [norm_pos_iff.mpr hc0ne]
  have hgamle : ‖gam.eval (RingHom.id ℂ) x‖ ≤ S * ‖spectralPoint q (1 - (t : ℂ))‖ ^ (B - 1) /
      (‖cA 0‖ / 2) := by
    rw [le_div_iff₀ hApos]
    calc ‖gam.eval (RingHom.id ℂ) x‖ * (‖cA 0‖ / 2)
        ≤ ‖gam.eval (RingHom.id ℂ) x‖ * ‖cA 0 + cA (ordD K D a) * x ^ (ordD K D a).toNat‖ :=
          mul_le_mul_of_nonneg_left hlo (norm_nonneg _)
      _ ≤ S * ‖spectralPoint q (1 - (t : ℂ))‖ ^ (B - 1) := hbound
  have hpow : ‖spectralPoint q (1 - (t : ℂ))‖ ^ (B - 1) = (q : ℝ) ^ (1 - B) * ‖x‖ ^ (1 - B) := by
    rw [hyn, mul_zpow, inv_zpow', inv_zpow', neg_sub]
  rw [hpow] at hgamle
  calc ‖gam.eval (RingHom.id ℂ) x‖ ≤ S * ((q : ℝ) ^ (1 - B) * ‖x‖ ^ (1 - B)) / (‖cA 0‖ / 2) :=
        hgamle
    _ = 2 * S * (q : ℝ) ^ (1 - B) / ‖cA 0‖ * ‖x‖ ^ (1 - B) := by
        field_simp

omit [TopologicalSpace D] [IsModuleTopology K D] [MeasurableSpace D] [BorelSpace D] in
theorem mem_lattice_of_mem_shell {m : ℤ} {y : D} (hy : y ∈ shell K D m) : y ∈ lattice K D m :=
  hy.1

/-- **Uniform lower bound.** Let `m₁` be such that `ψ(τ(y x)) = 1` for `y ∈ lattice K D m₁` and
`x ∈ lattice K D 0`. If `z ≠ 0` is fixed by a congruence subgroup `unitLattice K D k₀` and
`gam ≠ 0` is a gamma factor, for the Haar measure `μ`, of a set containing the coefficient
`unitCoefficient π z z`, then `orderAtZero gam ≥ 1 - m₁`. -/
theorem one_sub_le_orderAtZero [CharZero K] {q : ℕ} (hq : 1 < q) {absF : K → ℝ}
    (habs : IsNormalizedAbs q absF) (ψ : UnitaryAdditiveCharacter K) {m₁ : ℕ}
    (hm₁ : ∀ y ∈ lattice K D m₁, ∀ x ∈ lattice K D 0,
      traceBicharacter ψ (CentralSimple.reducedDegree K D) y x = 1)
    (μ : Measure D) [μ.IsAddHaarMeasure] {z : H} (hz0 : z ≠ 0) {k₀ : ℕ}
    (hz : ∀ u ∈ unitLattice K D k₀, π u z = z) {C : Set (D → ℂ)}
    (hC : unitCoefficient π z z ∈ C) {gam : RatFunc ℂ} (hgam0 : gam ≠ 0)
    (hgam : IsSimpleGammaFactor q absF (CentralSimple.reducedDegree K D) ψ μ C gam) :
    1 - (m₁ : ℤ) ≤ orderAtZero gam := by
  obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_mem_lattice_one (K := K) (D := D)
  set k := max k₀ (ordD K D a).toNat
  have hzk : ∀ u ∈ unitLattice K D k, π u z = z :=
    fun u hu => hz u (unitLattice_antitone (le_max_left _ _) hu)
  have hka : ordD K D a ≤ k := by
    have := Int.self_le_toNat (ordD K D a)
    have h2 : (ordD K D a).toNat ≤ k := le_max_right _ _
    omega
  have ha0' : a ∈ lattice K D 0 := lattice_antitone (by norm_num) ha1
  refine one_sub_le_orderAtZero_core π hq habs ψ hm₁ μ hz0 hzk ha0 ha1 hka hC hgam0 hgam m₁
    fun m hm => ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
  have hy' : y ∈ lattice K D m₁ := lattice_antitone hm (mem_lattice_of_mem_shell hy)
  rw [simpleFourier_testFunction_eq_zero μ ψ _ ha0' (hm₁ y hy'), zero_mul]

/-- **Order bound without fixed vectors.** Under the hypotheses of `one_sub_le_orderAtZero`, if
moreover `π` is unitary and `z` lies in a `π`-invariant subspace `T` without nonzero vectors fixed
by `unitLattice K D ℓ`, then `orderAtZero gam ≥ ℓ + 2 - m₁`. -/
theorem le_orderAtZero_of_no_fixed [CharZero K] {q : ℕ} (hq : 1 < q) {absF : K → ℝ}
    (habs : IsNormalizedAbs q absF) (ψ : UnitaryAdditiveCharacter K) {m₁ : ℕ}
    (hm₁ : ∀ y ∈ lattice K D m₁, ∀ x ∈ lattice K D 0,
      traceBicharacter ψ (CentralSimple.reducedDegree K D) y x = 1)
    (μ : Measure D) [μ.IsAddHaarMeasure]
    (hπ : ∀ (g : Dˣ) (v w : H), inner ℂ (π g v) (π g w) = inner ℂ v w) {z : H} (hz0 : z ≠ 0)
    {k₀ : ℕ} (hz : ∀ u ∈ unitLattice K D k₀, π u z = z) {C : Set (D → ℂ)}
    (hC : unitCoefficient π z z ∈ C) {gam : RatFunc ℂ} (hgam0 : gam ≠ 0)
    (hgam : IsSimpleGammaFactor q absF (CentralSimple.reducedDegree K D) ψ μ C gam) (ℓ : ℕ)
    (T : Submodule ℂ H) (hzT : z ∈ T) (hT : ∀ g : Dˣ, ∀ x ∈ T, π g x ∈ T)
    (hno : ∀ x ∈ T, (∀ u ∈ unitLattice K D ℓ, π u x = x) → x = 0) :
    (ℓ : ℤ) + 2 - m₁ ≤ orderAtZero gam := by
  obtain ⟨a, ha0, ha1⟩ := exists_ne_zero_mem_lattice_one (K := K) (D := D)
  set k := max (max k₀ (ordD K D a).toNat) ℓ
  have hzk : ∀ u ∈ unitLattice K D k, π u z = z :=
    fun u hu => hz u (unitLattice_antitone (le_trans (le_max_left _ _) (le_max_left _ _)) hu)
  have hka : ordD K D a ≤ k := by
    have := Int.self_le_toNat (ordD K D a)
    have h2 : (ordD K D a).toNat ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hℓk : ℓ ≤ k := le_max_right _ _
  have ha0' : a ∈ lattice K D 0 := lattice_antitone (by norm_num) ha1
  have h := one_sub_le_orderAtZero_core π hq habs ψ hm₁ μ hz0 hzk ha0 ha1 hka hC hgam0 hgam
    ((m₁ : ℤ) - ℓ - 1) fun m hm => ?_
  · omega
  have hΨSB := simpleFourier_testFunction_mem μ ψ (CentralSimple.reducedDegree K D)
    (by rw [CentralSimple.finrank_eq_reducedDegree_mul_self, sq]) k a
  have hΨ0 : ∀ y ∈ lattice K D m₁,
      simpleFourier ψ (CentralSimple.reducedDegree K D) μ (testFunction K D k a) y = 0 :=
    fun y hy => simpleFourier_testFunction_eq_zero μ ψ _ ha0' (hm₁ y hy)
  refine setIntegral_shell_eq_zero π hπ μ hΨSB hΨ0 hℓk (fun y hy u hu => ?_) hzk T hzT hT hno
  apply simpleFourier_testFunction_mul_right μ ψ _ ha0'
  intro x hx
  apply hm₁ _ _ x hx
  have h1 := mul_mem_lattice (mem_lattice_of_mem_shell hy) (mem_unitLattice.mp hu)
  exact lattice_antitone (by omega) h1

end Core

end Langlands.Automorphic.DivisionHeckeClass
