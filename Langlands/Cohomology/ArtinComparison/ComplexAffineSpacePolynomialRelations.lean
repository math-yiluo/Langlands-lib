import Langlands.Cohomology.ArtinComparison.ComplexAffineSpaceVanishingGerms
import Langlands.Cohomology.ArtinComparison.PolynomialGraph
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Polynomial generators of relations between holomorphic germs -/

noncomputable section

open Filter Set Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

open PolynomialGraph

variable {n l : ℕ}

local notation "A" => MvPolynomial (Fin n) ℂ
local notation "B" => MvPolynomial (Fin (n + l)) ℂ

private def baseCoordinates (p : Fin (n + l) → ℂ) : Fin n → ℂ :=
  fun i => p (Fin.castAdd l i)

private theorem baseCoordinates_append (u : Fin n → ℂ) (w : Fin l → ℂ) :
    baseCoordinates (Fin.append u w) = u :=
  funext fun _ => Fin.append_left _ _ _

private theorem analyticAt_baseCoordinates (p : Fin (n + l) → ℂ) :
    AnalyticAt ℂ (baseCoordinates (n := n) (l := l)) p :=
  AnalyticAt.pi fun i => (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin (n + l) => ℂ) (Fin.castAdd l i)).analyticAt p

private theorem aeval_basePolynomial (p : Fin (n + l) → ℂ) (P : A) :
    MvPolynomial.aeval p (basePolynomial l P) = MvPolynomial.aeval (baseCoordinates p) P :=
  MvPolynomial.aeval_rename _ _ _

private theorem analyticAt_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z : E} {u : E → Fin n → ℂ} {w : E → Fin l → ℂ}
    (hu : ∀ i, AnalyticAt ℂ (fun x => u x i) z)
    (hw : ∀ j, AnalyticAt ℂ (fun x => w x j) z) :
    AnalyticAt ℂ (fun x => Fin.append (u x) (w x)) z := by
  apply AnalyticAt.pi
  intro k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simpa only [Fin.append_left] using hu i
  · simpa only [Fin.append_right] using hw j

private abbrev zeroSection (l : ℕ) (u : Fin n → ℂ) : Fin (n + l) → ℂ :=
  Fin.append u 0

private theorem analyticAt_zeroSection (z : Fin n → ℂ) :
    AnalyticAt ℂ (zeroSection l) z :=
  analyticAt_append (fun i => (ContinuousLinearMap.proj (R := ℂ)
    (φ := fun _ : Fin n => ℂ) i).analyticAt z) (fun _ => analyticAt_const)

private abbrev coordinateLine (u : Fin n → ℂ) (i : Fin l) (t : ℂ) : Fin (n + l) → ℂ :=
  Fin.append u fun j => if j = i then t else 0

private theorem coordinateLine_zero (u : Fin n → ℂ) (i : Fin l) :
    coordinateLine u i 0 = zeroSection l u := by
  simp [coordinateLine, zeroSection, Pi.zero_def]

private theorem analyticAt_coordinateLine (u : Fin n → ℂ) (i : Fin l) :
    AnalyticAt ℂ (coordinateLine u i) 0 :=
  analyticAt_append (fun _ => analyticAt_const) fun j => by
    by_cases h : j = i
    · simp only [h, ite_true]
      exact analyticAt_id
    · simpa only [h, ite_false] using (analyticAt_const (𝕜 := ℂ) (v := (0 : ℂ)) (x := (0 : ℂ)))

private def linearFunction (f : Fin l → (Fin n → ℂ) → ℂ) (p : Fin (n + l) → ℂ) : ℂ :=
  ∑ i, f i (baseCoordinates p) * p (Fin.natAdd n i)

private theorem analyticAt_linearFunction {f : Fin l → (Fin n → ℂ) → ℂ} {p : Fin (n + l) → ℂ}
    (hf : ∀ i, AnalyticAt ℂ (f i) (baseCoordinates p)) :
    AnalyticAt ℂ (linearFunction f) p := by
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  exact ((hf i).comp (analyticAt_baseCoordinates p)).mul
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (n + l) => ℂ)
      (Fin.natAdd n i)).analyticAt p)

private theorem linearFunction_vanishes {z : Fin n → ℂ} (a : Fin l → A)
    (f : Fin l → (Fin n → ℂ) → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) z)
    (hrel : ∀ᶠ u in 𝓝 z, ∑ i, MvPolynomial.aeval u (a i) * f i u = 0)
    {j : Fin l} (hj : a j ≠ 0) :
    ∀ᶠ p in 𝓝 (zeroSection l z), p ∈ range (polynomialQuotientPoint (graphIdeal a)) →
      linearFunction f p = 0 := by
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.mp
    (hrel.and (eventually_all.mpr fun i => (hf i).eventually_analyticAt))
  let W : Set (Fin (n + l) → ℂ) := baseCoordinates ⁻¹' V
  have hW : IsOpen W := hVo.preimage <|
    continuous_pi fun i => continuous_apply (Fin.castAdd l i)
  have hWz : zeroSection l z ∈ W := by
    change baseCoordinates (zeroSection l z) ∈ V
    rwa [baseCoordinates_append]
  let I := graphIdeal a
  let Q := polynomialQuotientPoint I
  let b := Ideal.Quotient.mk I (basePolynomial l (a j))
  have hb : b ≠ 0 := fun h =>
    basePolynomial_not_mem_graphIdeal a hj (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let D : Set (AlgPoint ℂ (B ⧸ I) ℂ) := {q | q b ≠ 0}
  have hD : Dense D := dense_algPoint_eval_ne_zero hb
  have hQ : Continuous Q := continuous_polynomialQuotientPoint I
  have hE : EqOn (linearFunction f ∘ Q) (fun _ => 0) (Q ⁻¹' W ∩ D) := by
    intro q hq
    let p := Q q
    let u := baseCoordinates p
    have hne : MvPolynomial.aeval u (a j) ≠ 0 := by
      have he := aeval_polynomialQuotientPoint I q (basePolynomial l (a j))
      rw [aeval_basePolynomial] at he
      exact he ▸ hq.2
    have hcross (i : Fin l) :
        MvPolynomial.aeval u (a j) * p (Fin.natAdd n i) =
          MvPolynomial.aeval u (a i) * p (Fin.natAdd n j) := by
      have h := (mem_range_polynomialQuotientPoint I p).mp ⟨q, rfl⟩ _
        (crossPolynomial_mem_graphIdeal a i j)
      simpa only [map_sub, map_mul, MvPolynomial.aeval_X, aeval_basePolynomial, sub_eq_zero] using h
    change linearFunction f p = 0
    apply (mul_eq_zero.mp ?_).resolve_left hne
    change MvPolynomial.aeval u (a j) * (∑ i, f i u * p (Fin.natAdd n i)) = 0
    calc
      _ = (∑ i, MvPolynomial.aeval u (a i) * f i u) * p (Fin.natAdd n j) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [mul_left_comm, hcross i]
        ring
      _ = 0 := by rw [(hV u hq.1).1, zero_mul]
  have hFc : ContinuousOn (linearFunction f) W :=
    fun p hp => (analyticAt_linearFunction (hV (baseCoordinates p) hp).2).continuousAt.continuousWithinAt
  have hE' := hE.of_subset_closure (hFc.comp hQ.continuousOn fun _ h => h)
    continuousOn_const inter_subset_left (hD.open_subset_closure_inter (hW.preimage hQ))
  filter_upwards [hW.mem_nhds hWz] with p hp hpQ
  obtain ⟨q, rfl⟩ := hpQ
  exact hE' hp

private theorem eventually_coefficients_of_linearFunction {m : ℕ} {z : Fin n → ℂ}
    (a : Fin l → A) (f : Fin l → (Fin n → ℂ) → ℂ) (P : Fin m → B)
    (g : Fin m → (Fin (n + l) → ℂ) → ℂ) (hP : ∀ k, P k ∈ graphIdeal a)
    (hg : ∀ k, AnalyticAt ℂ (g k) (zeroSection l z))
    (heq : linearFunction f =ᶠ[𝓝 (zeroSection l z)]
      fun p => ∑ k, g k p * MvPolynomial.aeval p (P k)) :
    ∀ᶠ u in 𝓝 z, ∀ i, f i u =
      ∑ k, g k (zeroSection l u) * MvPolynomial.aeval u (graphColumn (P k) i) := by
  obtain ⟨U, hU, hUo, hzU⟩ := eventually_nhds_iff.mp
    (heq.and (eventually_all.mpr fun k => (hg k).eventually_analyticAt))
  have hzero : Tendsto (zeroSection l) (𝓝 z) (𝓝 (zeroSection l z)) :=
    (analyticAt_zeroSection z).continuousAt
  filter_upwards [hzero.eventually (hUo.mem_nhds hzU)] with u hu i
  let line := coordinateLine u i
  have hl := analyticAt_coordinateLine u i
  have hlzero : line 0 = zeroSection l u := coordinateLine_zero u i
  have hT : Tendsto line (𝓝 0) (𝓝 (zeroSection l u)) :=
    hlzero ▸ (hl.continuousAt : Tendsto line (𝓝 0) (𝓝 (line 0)))
  have he : (fun t => linearFunction f (line t)) =ᶠ[𝓝 0]
      fun t => ∑ k, g k (line t) * MvPolynomial.aeval (line t) (P k) := by
    filter_upwards [hT.eventually (hUo.mem_nhds hu)] with t ht
    exact (hU (line t) ht).1
  have heval (t : ℂ) : linearFunction f (line t) = f i u * t := by
    simp only [linearFunction, line, coordinateLine, baseCoordinates_append, Fin.append_right,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hleft : HasDerivAt (fun t => linearFunction f (line t)) (f i u) 0 := by
    simpa only [heval, mul_one] using (hasDerivAt_id' (0 : ℂ)).const_mul (f i u)
  have hright : HasDerivAt (fun t => ∑ k, g k (line t) * MvPolynomial.aeval (line t) (P k))
      (∑ k, g k (zeroSection l u) * MvPolynomial.aeval u (graphColumn (P k) i)) 0 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    have hgk : AnalyticAt ℂ (g k) (line 0) := by
      rw [hlzero]
      exact (hU _ hu).2 k
    have hPk : HasDerivAt (fun t => MvPolynomial.aeval (line t) (P k))
        (MvPolynomial.aeval u (graphColumn (P k) i)) 0 := hasDerivAt_graphColumn u (P k) i
    simpa only [Function.comp_apply, hlzero, aeval_append_zero_of_mem_graphIdeal (hP k) u,
      mul_zero, zero_add] using (hgk.comp hl).differentiableAt.hasDerivAt.fun_mul hPk
  exact hleft.unique (hright.congr_of_eventuallyEq he)

/-- Every relation between polynomial coefficients and analytic germs is an analytic linear
combination of polynomial relations, assuming the analytic Nullstellensatz for closed immersions. -/
theorem exists_polynomial_relations_of_analytic_relation
    (hNS : ClosedImmersionVanishingGermsStatement) {z : Fin n → ℂ} (a : Fin l → A)
    (f : Fin l → (Fin n → ℂ) → ℂ) (hf : ∀ i, AnalyticAt ℂ (f i) z)
    (hrel : ∀ᶠ u in 𝓝 z, ∑ i, MvPolynomial.aeval u (a i) * f i u = 0) :
    ∃ (m : ℕ) (C : Fin m → Fin l → A) (g : Fin m → (Fin n → ℂ) → ℂ),
      (∀ k, ∑ i, a i * C k i = 0) ∧ (∀ k, AnalyticAt ℂ (g k) z) ∧
        ∀ᶠ u in 𝓝 z, ∀ i, f i u = ∑ k, g k u * MvPolynomial.aeval u (C k i) := by
  by_cases ha : ∀ i, a i = 0
  · refine ⟨l, fun k i => if i = k then 1 else 0, f, fun k => ?_, hf, ?_⟩
    · simp [ha]
    · exact Eventually.of_forall fun u i => by
        simp only [apply_ite, map_one, map_zero, mul_one, mul_zero, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
  push Not at ha
  obtain ⟨j, hj⟩ := ha
  have hz : zeroSection l z ∈ range (polynomialQuotientPoint (graphIdeal a)) :=
    (mem_range_polynomialQuotientPoint _ _).mpr fun _ hP =>
      aeval_append_zero_of_mem_graphIdeal hP z
  have hF : AnalyticAt ℂ (linearFunction f) (zeroSection l z) := by
    apply analyticAt_linearFunction
    rw [baseCoordinates_append]
    exact hf
  obtain ⟨m, P, g, hP, hg, heq⟩ := exists_polynomial_expression_of_vanishing_germ hNS
    (graphIdeal a) hz hF (linearFunction_vanishes a f hf hrel hj)
  refine ⟨m, fun k i => graphColumn (P k) i, fun k u => g k (zeroSection l u), ?_,
    fun k => (hg k).comp (analyticAt_zeroSection z), ?_⟩
  · intro k
    have hk : graphMap a (P k) = 0 := hP k
    simpa only [hk, Polynomial.coeff_zero] using (graphMap_coeff_one a (P k)).symm
  · exact eventually_coefficients_of_linearFunction a f P g hP hg heq

end Langlands.Cohomology.ArtinComparison
