import Langlands.Analysis.ConeIntegralPolynomialExponential

/-! # The all-root term of a truncated cone integral

The cone using a root inequality in every coordinate has vertex zero for
every displacement. After subtracting its continued integral, the
truncated integral has exponents from the proper mixed cones. The
decomposition extends across their denominator hyperplanes.
-/

noncomputable section

open Filter MeasureTheory Topology
open scoped Classical

set_option autoImplicit false

namespace Langlands.Analysis.ConeIntegral

open Langlands.Global (negativeOrthantRegularizedIntegral polynomialFunctions)
open PolyExpLimit

section Cone

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {a w : ι → E →ₗ[ℝ] ℝ}
  (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
  (μ : Measure E) [μ.IsAddHaarMeasure]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem conePoint_univ (x : ι → ℝ) : conePoint hb Finset.univ x = 0 := by
  apply (hb Finset.univ).injective
  rw [map_zero, mixed_conePoint]
  ext i
  simp [vertexCoord_apply]

/-- The continued integral of the cone with all root inequalities and vertex zero. -/
def allRootConeValue (lam : E →ₗ[ℝ] ℂ) (P : MvPolynomial ι ℂ) : ℂ :=
  (changeConst μ (coneEquiv hb Finset.univ) : ℂ) *
    negativeOrthantRegularizedIntegral
      (fun i => lam (coneEquiv hb Finset.univ (bvec i))) P

omit [FiniteDimensional ℝ E] in
theorem allRootConeValue_eq_integral (lam : E →ₗ[ℝ] ℂ)
    {p : E → ℂ} {P : MvPolynomial ι ℂ}
    (hP : ∀ c, p (coneEquiv hb Finset.univ c) = MvPolynomial.eval (fun i => (c i : ℂ)) P)
    (hlam : ∀ i, 0 < (lam (coneEquiv hb Finset.univ (bvec i))).re) (x : ι → ℝ) :
    (∫ h, (region a w Finset.univ x).indicator (fun h => Complex.exp (lam h) * p h) h ∂μ) =
      allRootConeValue hb μ lam P := by
  have h := (integral_region hb μ Finset.univ x lam p P (fun c => by
    rw [conePoint_univ, zero_add]
    exact hP c) hlam).2
  simpa only [allRootConeValue, conePoint_univ, map_zero, Complex.exp_zero, mul_one] using h

set_option maxHeartbeats 800000 in
private theorem exists_coneForm_with_allRootValue
    (hbdd : ∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R)
    (ν : E →ₗ[ℝ] ℝ) (hν : ∀ S i, 0 < ν (coneEquiv hb S (bvec i)))
    {d : ℕ} {p : E → ℂ} (hp : p ∈ polynomialFunctions E d) :
    ∃ P : MvPolynomial ι ℂ,
      (∀ c, p (coneEquiv hb Finset.univ c) = MvPolynomial.eval (fun i => (c i : ℂ)) P) ∧
      ∀ lam : E →ₗ[ℝ] ℂ, (∀ S i, lam (coneEquiv hb S (bvec i)) ≠ 0) →
        ∃ Q : Finset ι → (ι → ℝ) → ℂ,
          (∀ S, Q S ∈ polynomialFunctions (ι → ℝ) d) ∧
          (∀ x, Q Finset.univ x = allRootConeValue hb μ lam P) ∧
          ∀ x, coneIntegral μ a w lam p x =
            ∑ S, Q S x * Complex.exp (lam (conePoint hb S x)) := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, ℓ, rfl⟩ := hf
    refine ⟨genPoly hb ℓ Finset.univ 0, fun c => ?_, fun lam hlam => ?_⟩
    · simpa only [zero_add] using (eval_genPoly hb ℓ Finset.univ 0 c).symm
    let Q (S : Finset ι) (x : ι → ℝ) :=
      (-1 : ℂ) ^ (Finset.univ \ S).card * (changeConst μ (coneEquiv hb S) : ℂ) *
        negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i)))
          (genPoly hb ℓ S (conePoint hb S x))
    refine ⟨Q, fun S => ?_, fun x => ?_, fun x => ?_⟩
    · let I (J : Finset (Fin k)) :=
        negativeOrthantRegularizedIntegral (fun i => lam (coneEquiv hb S (bvec i)))
          (∏ j ∈ Finset.univ \ J,
            ∑ i, MvPolynomial.C ((ℓ j (coneEquiv hb S (bvec i)) : ℝ) : ℂ) * MvPolynomial.X i)
      have hmonomial (J : Finset (Fin k)) :
          (fun x : ι → ℝ => ∏ j ∈ J,
            ((ℓ j (conePoint hb S x) : ℝ) : ℂ)) ∈ polynomialFunctions (ι → ℝ) d :=
        pol_mono (((Finset.card_le_univ J).trans_eq (Fintype.card_fin k)).trans hk)
          (prod_finset_mem_pol J fun j => ℓ j ∘ₗ conePoint hb S)
      have h := Submodule.smul_mem _
        ((-1 : ℂ) ^ (Finset.univ \ S).card * (changeConst μ (coneEquiv hb S) : ℂ))
        (Submodule.sum_mem _ fun J (_ : J ∈ Finset.univ) =>
          Submodule.smul_mem _ (I J) (hmonomial J))
      convert h using 1
      funext x
      simp only [Q, negativeOrthantRegularizedIntegral_genPoly, Pi.smul_apply, Finset.sum_apply,
        smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun J _ => mul_comm _ _
    · simp [Q, conePoint_univ, allRootConeValue]
    · have hcont : Continuous fun h : E => ∏ j, ((ℓ j h : ℝ) : ℂ) :=
        continuous_finsetProd _ fun j _ =>
          Complex.continuous_ofReal.comp (ℓ j).continuous_of_finiteDimensional
      rw [coneIntegral_eq_coneSum hb μ hbdd ν hν hcont x
        (fun S => genPoly hb ℓ S (conePoint hb S x)) (fun S c => (eval_genPoly hb ℓ S _ c).symm)
        lam hlam]
      refine Finset.sum_congr rfl fun S _ => ?_
      dsimp only [Q]
      ring
  | zero =>
    refine ⟨0, fun _ => by simp, fun _ _ => ⟨0, fun _ => zero_mem _, fun _ => ?_, fun _ => ?_⟩⟩
    · simp [allRootConeValue, negativeOrthantRegularizedIntegral]
    · simp [coneIntegral]
  | add f g hf hg ihf ihg =>
    obtain ⟨P₁, hP₁, h₁⟩ := ihf
    obtain ⟨P₂, hP₂, h₂⟩ := ihg
    refine ⟨P₁ + P₂, fun c => by simp [hP₁ c, hP₂ c], fun lam hlam => ?_⟩
    obtain ⟨Q₁, hQ₁, htop₁, heq₁⟩ := h₁ lam hlam
    obtain ⟨Q₂, hQ₂, htop₂, heq₂⟩ := h₂ lam hlam
    refine ⟨Q₁ + Q₂, fun S => add_mem (hQ₁ S) (hQ₂ S), fun x => ?_, fun x => ?_⟩
    · simp only [Pi.add_apply, htop₁ x, htop₂ x, allRootConeValue,
        negativeOrthantRegularizedIntegral_add, mul_add]
    · rw [coneIntegral_add μ hbdd lam (continuous_of_mem_pol hf) (continuous_of_mem_pol hg),
        heq₁, heq₂, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => (add_mul _ _ _).symm
  | smul c f hf ih =>
    obtain ⟨P, hP, h⟩ := ih
    refine ⟨MvPolynomial.C c * P, fun v => by simp [hP v, smul_eq_mul], fun lam hlam => ?_⟩
    obtain ⟨Q, hQ, htop, heq⟩ := h lam hlam
    refine ⟨c • Q, fun S => Submodule.smul_mem _ c (hQ S), fun x => ?_, fun x => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, htop x, allRootConeValue,
        negativeOrthantRegularizedIntegral_C_mul]
      ring
    · rw [coneIntegral_smul, heq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun S _ => (mul_assoc _ _ _).symm

end Cone

/-- Subtracting the continued all-root cone leaves only the proper cone exponents.
The hypotheses permit vanishing denominators at proper cones. -/
def ConeIntegralAllRootTermStatement : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (a w : ι → E →ₗ[ℝ] ℝ) (hb : ∀ S : Finset ι, Function.Bijective (mixed a w S))
    (μ : Measure E) [μ.IsAddHaarMeasure],
    (∀ x : ι → ℝ, ∃ R : ℝ, ∀ h, gammaProd a w h x ≠ 0 → ‖h‖ ≤ R) →
    ∀ (ν : E →ₗ[ℝ] ℝ), (∀ S i, 0 < ν (coneEquiv hb S (bvec i))) →
    ∀ (lam : E →ₗ[ℝ] ℂ), (∀ i, lam (coneEquiv hb Finset.univ (bvec i)) ≠ 0) →
    ∀ {d : ℕ} {p : E → ℂ}, p ∈ polynomialFunctions E d →
    ∃ P : MvPolynomial ι ℂ,
      (∀ c, p (coneEquiv hb Finset.univ c) = MvPolynomial.eval (fun i => (c i : ℂ)) P) ∧
      IsPolyExpWithin (Set.range fun S : {S : Finset ι // S ≠ Finset.univ} =>
        lam ∘ₗ conePoint hb S.val) ((2 ^ Fintype.card ι - 1) * (d + 1))
        (fun x => coneIntegral μ a w lam p x - allRootConeValue hb μ lam P)

set_option maxHeartbeats 1200000 in
theorem coneIntegralAllRootTerm : ConeIntegralAllRootTermStatement := by
  intro ι _ _ E _ _ _ _ _ a w hb μ _ hbdd ν hν lam hlam d p hp
  obtain ⟨P, hP, hgeneric⟩ := exists_coneForm_with_allRootValue hb μ hbdd ν hν hp
  refine ⟨P, hP, ?_⟩
  let ν' : E →ₗ[ℝ] ℂ := Complex.ofRealCLM.toLinearMap ∘ₗ ν
  let t (n : ℕ) : ℂ := ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
  have ht : Tendsto t atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have htne (n : ℕ) : t n ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (one_div_ne_zero (by positivity))
  have happ (z : ℂ) (v : E) : (lam + z • ν') v = lam v + z * ν' v := by
    simp [smul_eq_mul]
  have hlim (v : E) : Tendsto (fun n => (lam + t n • ν') v) atTop (𝓝 (lam v)) := by
    simpa only [happ, zero_mul, add_zero] using (ht.mul_const (ν' v)).const_add (lam v)
  have hgood : ∀ᶠ n in atTop, ∀ S i, (lam + t n • ν') (coneEquiv hb S (bvec i)) ≠ 0 := by
    simp_rw [eventually_all]
    intro S i
    let v := coneEquiv hb S (bvec i)
    by_cases h : lam v = 0
    · have hn : ν' v ≠ 0 := Complex.ofReal_ne_zero.mpr (hν S i).ne'
      exact Eventually.of_forall fun n => by
        change (lam + t n • ν') v ≠ 0
        rw [happ, h, zero_add]
        exact mul_ne_zero (htne n) hn
    · exact (hlim v).eventually (eventually_ne_nhds h)
  obtain ⟨N, hN⟩ := hgood.exists_forall_of_atTop
  let z (n : ℕ) := t (n + N)
  have hz : Tendsto z atTop (𝓝 0) := ht.comp (tendsto_add_atTop_nat N)
  let lam' (n : ℕ) : E →ₗ[ℝ] ℂ := lam + z n • ν'
  choose Q hQ htop heq using fun n =>
    hgeneric (lam' n) (hN (n + N) (Nat.le_add_left N n))
  let S₀ := Finset.univ.erase (Finset.univ : Finset ι)
  let e := S₀.equivFin.symm
  let q (j : Fin S₀.card) := (e j).val
  let lamSeq (n : ℕ) (j : Fin S₀.card) := lam' n ∘ₗ conePoint hb (q j)
  let lamLim (j : Fin S₀.card) := lam ∘ₗ conePoint hb (q j)
  let qSeq (n : ℕ) (j : Fin S₀.card) := Q n (q j)
  let G (x : ι → ℝ) := coneIntegral μ a w lam p x - allRootConeValue hb μ lam P
  have hpoint (j : Fin S₀.card) (x : ι → ℝ) :
      Tendsto (fun n => lamSeq n j x) atTop (𝓝 (lamLim j x)) :=
    (hlim (conePoint hb (q j) x)).comp (tendsto_add_atTop_nat N)
  have hsum (n : ℕ) (x : ι → ℝ) :
      (∑ j, qSeq n j x * Complex.exp (lamSeq n j x)) =
        coneIntegral μ a w (lam' n) p x - allRootConeValue hb μ (lam' n) P := by
    let term (S : Finset ι) := Q n S x * Complex.exp (lam' n (conePoint hb S x))
    change (∑ j, term (e j).val) = _
    rw [Equiv.sum_comp e (fun S : S₀ => term S.val), Finset.sum_coe_sort, heq n x,
      ← Finset.sum_erase_add _ term (Finset.mem_univ Finset.univ)]
    simp only [term, htop, conePoint_univ, map_zero, Complex.exp_zero, mul_one,
      add_sub_cancel_right]
    rfl
  have htoplim : Tendsto (fun n => allRootConeValue hb μ (lam' n) P) atTop
      (𝓝 (allRootConeValue hb μ lam P)) := by
    let Z (z : ℂ) (i : ι) := (lam + z • ν') (coneEquiv hb Finset.univ (bvec i))
    have hZ (i : ι) : DifferentiableAt ℂ (fun z => Z z i) 0 := by
      simpa only [Z, happ, id_eq] using
        ((differentiableAt_id.mul_const (ν' (coneEquiv hb Finset.univ (bvec i)))).const_add
          (lam (coneEquiv hb Finset.univ (bvec i))))
    have hZne (i : ι) : Z 0 i ≠ 0 := by simpa [Z] using hlam i
    have hc := (differentiableAt_negativeOrthantRegularizedIntegral hZ hZne P).continuousAt
    simpa only [allRootConeValue, Function.comp_def, Z, lam', zero_smul, add_zero] using
      (hc.tendsto.comp hz).const_mul (changeConst μ (coneEquiv hb Finset.univ) : ℂ)
  have hconv (x : ι → ℝ) : Tendsto
      (fun n => ∑ j, qSeq n j x * Complex.exp (lamSeq n j x)) atTop (𝓝 (G x)) := by
    simp_rw [hsum]
    have hc := (hasDerivAt_coneIntegral μ hbdd (continuous_of_mem_pol hp) lam ν' x 0).continuousAt
    have h := hc.tendsto.comp hz
    simpa only [G, lam', Function.comp_def, zero_smul, add_zero] using h.sub htoplim
  have hloose := mem_loose_of_tendsto (fun _ => d) lamSeq lamLim hpoint qSeq
    (fun n j => hQ n (q j)) G hconv
  have hpoly := isPolyExpWithin_of_tendsto (fun _ => d) lamSeq lamLim hpoint qSeq
    (fun n j => hQ n (q j)) G hloose hconv
  have hcard : S₀.card = 2 ^ Fintype.card ι - 1 := by
    simp [S₀, Finset.card_erase_of_mem, Fintype.card_finset]
  have hsub : Set.range lamLim ⊆ Set.range fun S : {S : Finset ι // S ≠ Finset.univ} =>
      lam ∘ₗ conePoint hb S.val := by
    rintro _ ⟨j, rfl⟩
    exact ⟨⟨q j, (Finset.mem_erase.mp (e j).property).1⟩, rfl⟩
  have hbound : (∑ _ : Fin S₀.card, (d + 1)) = (2 ^ Fintype.card ι - 1) * (d + 1) := by
    simp [hcard]
  rw [hbound] at hpoly
  exact hpoly.mono_exponents hsub

end Langlands.Analysis.ConeIntegral
