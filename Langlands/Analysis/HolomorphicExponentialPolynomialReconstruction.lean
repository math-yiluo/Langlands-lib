import Langlands.Analysis.HolomorphicSystemRealExtension
import Langlands.Analysis.LogarithmicPolynomialRegrouping

/-! # Finite reconstruction of exponential polynomials with holomorphic parameters -/

noncomputable section

open Set Filter MvPolynomial
open scoped Classical Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Finitely many real evaluations reconstruct the polynomials in a finite
logarithmic exponential sum with fixed exponents and a uniform degree bound. -/
theorem exists_logarithmicPolynomialInterpolation
    (c : J → ι → ℂ) (hc : Function.Injective c) (d : ℕ) (r : ι → ℝ) :
    ∃ (n : ℕ) (a : Fin n → ι → ℝ) (b : Fin n → J → MvPolynomial ι ℂ),
      (∀ j i, a j i < r i) ∧ (∀ j k, (b j k).totalDegree ≤ d) ∧
      ∀ p : J → MvPolynomial ι ℂ, (∀ k, (p k).totalDegree ≤ d) →
        ∀ k, p k = ∑ j, (∑ l, logarithmicPolynomialTerm (p l) (c l) (a j)) • b j k := by
  let W := restrictTotalDegree ι ℂ d
  let V := J → W
  let U := {x : ι → ℝ | ∀ i, x i < r i}
  let ev (x : U) : Module.Dual ℂ V :=
    { toFun := fun p => ∑ j, logarithmicPolynomialTerm (p j).val (c j) x.val
      map_add' := fun p q => by
        change (∑ j, logarithmicPolynomialTerm ((p j).val + (q j).val) (c j) x.val) = _
        simp only [logarithmicPolynomialTerm, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun t p => by
        change (∑ j, logarithmicPolynomialTerm (t • (p j).val) (c j) x.val) = _
        simp only [RingHom.id_apply, logarithmicPolynomialTerm, smul_eq_C_mul, map_mul,
          eval_C, mul_assoc, smul_eq_mul, Finset.mul_sum] }
  have hvanish (p : V) (hp : ∀ x : U, ev x p = 0) : p = 0 := by
    let b : J ↪ (ι → ℂ) := ⟨c, hc⟩
    let B : Finset (ι → ℂ) := Finset.univ.map b
    let q : (ι → ℂ) → MvPolynomial ι ℂ := Function.extend c (fun j => (p j).val) 0
    have hq (j : J) : q (c j) = (p j).val := hc.extend_apply _ _ _
    have hz (η : ι → ℂ) (hη : η ∉ B) : q η = 0 := by
      apply Function.extend_apply'
      rintro ⟨j, rfl⟩
      exact hη (Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have hcover : HasLogarithmicExponentShiftCover {η | q η ≠ 0} :=
      ⟨B, fun η hη => ⟨η, by by_contra hb; exact hη (hz η hb), 0, by simp⟩⟩
    have hdeg (η : ι → ℂ) : (q η).totalDegree ≤ d := by
      by_cases hη : η ∈ B
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hη
        rw [show b j = c j from rfl, hq]
        exact (mem_restrictTotalDegree _ _ _).mp (p j).property
      · simp [hz η hη]
    have hzero := eval_eq_zero_of_hasSum_logarithmicPolynomial_zero q d r hcover hdeg
      (fun x hx => by
        change (Summable fun η => ‖logarithmicPolynomialTerm (q η) η x‖) ∧
          HasSum (fun η => logarithmicPolynomialTerm (q η) η x) 0
        have hterm (η : ι → ℂ) (hη : η ∉ B) :
            logarithmicPolynomialTerm (q η) η x = 0 := by
          simp [logarithmicPolynomialTerm, hz η hη]
        have habs : Summable (fun η => ‖logarithmicPolynomialTerm (q η) η x‖) :=
          (hasSum_sum_of_ne_finset_zero (s := B) (fun η hη => by rw [hterm η hη, norm_zero])).summable
        refine ⟨habs, ?_⟩
        have hsum : ∑ η ∈ B, logarithmicPolynomialTerm (q η) η x = 0 := by
          have h := hp ⟨x, hx⟩
          change ∑ j, logarithmicPolynomialTerm (p j).val (c j) x = 0 at h
          simpa only [B, Finset.sum_map, show ∀ j, b j = c j from fun _ => rfl, hq] using h
        exact hsum ▸ hasSum_sum_of_ne_finset_zero hterm)
    funext j
    apply Subtype.ext
    change (p j).val = 0
    apply mvPolynomial_eq_of_eval_eq_on_open isOpen_univ (Set.univ_nonempty (α := ι → ℝ))
    intro x _
    rw [map_zero]
    simpa only [hq] using hzero (c j) x
  obtain ⟨T, hT⟩ := PolyExpLimit.exists_finset_separating ev hvanish
  let sample : V →ₗ[ℂ] T → ℂ := LinearMap.pi fun t : T => ev t.val
  have hker : LinearMap.ker sample = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    exact fun p hp => hT p fun t ht => congrFun hp ⟨t, ht⟩
  obtain ⟨L, hL⟩ := sample.exists_leftInverse_of_injective hker
  let e := (Fintype.equivFin T).symm
  let delta (t : T) : T → ℂ := fun t' => if t = t' then 1 else 0
  refine ⟨Fintype.card T, fun j => (e j).val.val, fun j k => (L (delta (e j)) k).val,
    fun j => (e j).val.property, fun j k =>
      (mem_restrictTotalDegree _ _ _).mp (L (delta (e j)) k).property, ?_⟩
  intro p hp k
  let v : V := fun j => ⟨p j, (mem_restrictTotalDegree _ _ _).mpr (hp j)⟩
  let read : V →ₗ[ℂ] MvPolynomial ι ℂ := W.subtype.comp (LinearMap.proj k)
  let recover := read.comp L
  have he : recover (sample v) = p k := by
    change read ((L.comp sample) v) = _
    rw [hL]
    rfl
  rw [← he, LinearMap.pi_apply_eq_sum_univ]
  exact (e.sum_comp fun t => sample v t • recover (delta t)).symm

variable {X : Type*} {n : ℕ}

/-- Assemble a coefficient polynomial from its fixed interpolation polynomials
and samples of a parameter-dependent function. -/
def logarithmicPolynomialReconstruction
    (a : Fin n → ι → ℝ) (b : Fin n → J → MvPolynomial ι ℂ)
    (F : (ι → ℝ) → X → ℂ) (j : J) (z : X) : MvPolynomial ι ℂ :=
  ∑ t, F (a t) z • b t j

omit [Fintype ι] [Fintype J] in
theorem totalDegree_logarithmicPolynomialReconstruction_le
    (a : Fin n → ι → ℝ) (b : Fin n → J → MvPolynomial ι ℂ)
    (F : (ι → ℝ) → X → ℂ) (d : ℕ) (hb : ∀ t j, (b t j).totalDegree ≤ d)
    (j : J) (z : X) : (logarithmicPolynomialReconstruction a b F j z).totalDegree ≤ d := by
  apply (mem_restrictTotalDegree _ _ _).mp
  exact Submodule.sum_mem _ (fun t _ => Submodule.smul_mem _ _
    ((mem_restrictTotalDegree _ _ _).mpr (hb t j)))

universe u

variable {τ : Type u} [Fintype τ]

omit [Fintype ι] [Fintype J] in
theorem differentiableOn_eval_logarithmicPolynomialReconstruction
    (a : Fin n → ι → ℝ) (b : Fin n → J → MvPolynomial ι ℂ)
    (F : (ι → ℝ) → (τ → ℂ) → ℂ) {U : Set (τ → ℂ)}
    (hF : ∀ x, DifferentiableOn ℂ (F x) U) (j : J) (w : ι → ℂ) :
    DifferentiableOn ℂ (fun z => eval w (logarithmicPolynomialReconstruction a b F j z)) U := by
  simp only [logarithmicPolynomialReconstruction, smul_eq_C_mul, map_sum, map_mul, eval_C]
  exact DifferentiableOn.fun_sum fun t _ => (hF (a t)).mul_const _

/-- A finite exponential-polynomial representation on a real open parameter
slice extends throughout the connected complex domain by reconstruction from
fixed samples. -/
theorem eqOn_logarithmicPolynomialReconstruction
    (c : J → ι → ℂ) (d : ℕ)
    (a : Fin n → ι → ℝ) (b : Fin n → J → MvPolynomial ι ℂ)
    (hinterp : ∀ p : J → MvPolynomial ι ℂ, (∀ j, (p j).totalDegree ≤ d) →
      ∀ k, p k = ∑ t, (∑ j, logarithmicPolynomialTerm (p j) (c j) (a t)) • b t k)
    (F : (ι → ℝ) → (τ → ℂ) → ℂ)
    {U U₀ : Set (τ → ℂ)} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hU₀ : IsOpen U₀) (hsub : U₀ ⊆ U) {z₀ : τ → ℝ} (hz₀ : realCoordinateInclusion z₀ ∈ U₀)
    (hF : ∀ x, DifferentiableOn ℂ (F x) U)
    (hrep : ∀ z : τ → ℝ, realCoordinateInclusion z ∈ U₀ →
      ∃ p : J → MvPolynomial ι ℂ, (∀ j, (p j).totalDegree ≤ d) ∧
        ∀ x, F x (realCoordinateInclusion z) = ∑ j, logarithmicPolynomialTerm (p j) (c j) x)
    (x : ι → ℝ) :
    EqOn (F x) (fun z => ∑ j, logarithmicPolynomialTerm
      (logarithmicPolynomialReconstruction a b F j z) (c j) x) U := by
  let g (z : τ → ℂ) := ∑ j, logarithmicPolynomialTerm
    (logarithmicPolynomialReconstruction a b F j z) (c j) x
  have hg : DifferentiableOn ℂ g U := by
    apply DifferentiableOn.fun_sum
    intro j _
    exact (differentiableOn_eval_logarithmicPolynomialReconstruction a b F hF j
      (fun i => (x i : ℂ))).mul_const _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU₀ _ hz₀
  have hB := hball.trans hsub
  have hc : realCoordinateInclusion z₀ ∈ Metric.ball (realCoordinateInclusion z₀) ε :=
    Metric.mem_ball_self hε
  let up : ℂ ≃L[ℂ] ULift.{u} ℂ := ContinuousLinearEquiv.ulift.symm
  have hdu {f : (τ → ℂ) → ℂ} (hf : DifferentiableOn ℂ f U) :
      AnalyticOnNhd ℂ (up ∘ f) U := by
    apply SeveralComplex.analyticOnNhd_of_differentiableOn hU
    exact up.toContinuousLinearMap.differentiable.comp_differentiableOn hf
  have he : EqOn (up ∘ F x) (up ∘ g) (Metric.ball (realCoordinateInclusion z₀) ε) :=
    eqOn_of_realCoordinateInclusion (F := up ∘ F x) (G := up ∘ g)
      Metric.isOpen_ball (convex_ball _ _).isPreconnected hc
      ((hdu (hF x)).mono hB) ((hdu hg).mono hB) (by
        intro z hz
        obtain ⟨p, hp, hsum⟩ := hrep z (hball hz)
        have hq (j : J) : logarithmicPolynomialReconstruction a b F j (realCoordinateInclusion z) =
            p j := by
          simp only [logarithmicPolynomialReconstruction, hsum]
          exact (hinterp p hp j).symm
        apply congrArg up
        simpa only [g, hq] using hsum x)
  have hnear : (up ∘ F x) =ᶠ[𝓝 (realCoordinateInclusion z₀)] (up ∘ g) := by
    filter_upwards [Metric.ball_mem_nhds (realCoordinateInclusion z₀) hε] with z hz
    exact he hz
  intro z hz
  exact up.injective ((hdu (hF x)).eqOn_of_preconnected_of_eventuallyEq
    (hdu hg) hconn (hsub hz₀) hnear hz)

end Langlands.Analysis
