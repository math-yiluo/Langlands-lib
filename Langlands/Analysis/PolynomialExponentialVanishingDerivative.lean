import Langlands.Analysis.PolynomialExponentialCoefficientSampling

/-! # The zero exponent in a derivative of a translated family -/

noncomputable section

open Filter
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis.PolyExpLimit

open Langlands.Global (polynomialFunctions)

private theorem sample_eq_zero_of_isPolyExpWithin {V : Type} [AddCommGroup V] [Module ℝ V]
    (S : Finset (V →ₗ[ℝ] ℂ)) (h0 : 0 ∈ S) (d : ℕ) {m : ℕ}
    (point : Fin m → V) (weight : Fin m → ℂ) (x₀ : V)
    (hsample : ∀ p : S → V → ℂ, (∀ a, p a ∈ polynomialFunctions V d) →
      p ⟨0, h0⟩ x₀ = ∑ j, weight j * ∑ a : S, p a (point j) * Complex.exp (a.val (point j)))
    {f : V → ℂ} (hf : IsPolyExpWithin ((↑S : Set (V →ₗ[ℝ] ℂ)) \ {0}) d f) :
    ∑ j, weight j * f (point j) = 0 := by
  classical
  let L (g : V → ℂ) := ∑ j : Fin m, weight j * g (point j)
  have hsingle (a : S) (ha : a.val ≠ 0) {q : V → ℂ}
      (hq : q ∈ polynomialFunctions V d) : L (fun x => q x * Complex.exp (a.val x)) = 0 := by
    let ps : S → V → ℂ := Pi.single a q
    have hps (b : S) : ps b ∈ polynomialFunctions V d := by
      by_cases h : b = a
      · subst b
        simpa [ps] using hq
      · simpa only [ps, Pi.single_eq_of_ne h] using (polynomialFunctions V d).zero_mem
    have hzero : (⟨0, h0⟩ : S) ≠ a := fun h => ha (congrArg Subtype.val h).symm
    have hsum (x : V) :
        (∑ b : S, ps b x * Complex.exp (b.val x)) = q x * Complex.exp (a.val x) := by
      rw [Finset.sum_eq_single a]
      · simp [ps]
      · intro b _ hb
        simp only [ps, Pi.single_eq_of_ne hb, Pi.zero_apply, zero_mul]
      · simp
    have h := (hsample ps hps).symm
    simp only [hsum] at h
    simpa only [L, ps, Pi.single_eq_of_ne hzero, Pi.zero_apply] using h
  have hkill {g : V → ℂ} (hg : IsPolyExpWithin ((↑S : Set (V →ₗ[ℝ] ℂ)) \ {0}) d g) :
      L g = 0 := by
    obtain ⟨n, lam, dn, q, hlam, hq, hn, he⟩ := hg
    have hterm (i : Fin n) : L (fun x => q i x * Complex.exp (lam i x)) = 0 := by
      let a : S := ⟨lam i, (hlam i).1⟩
      have ha : a.val ≠ 0 := fun h => (hlam i).2 (Set.mem_singleton_iff.mpr h)
      have hdi : dn i + 1 ≤ d :=
        (Finset.single_le_sum (f := fun j => dn j + 1)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans hn
      exact hsingle a ha (pol_mono (Nat.le_of_succ_le hdi) (hq i))
    have hsplit : L g = ∑ i, L (fun x => q i x * Complex.exp (lam i x)) := by
      unfold L
      simp_rw [he, Finset.mul_sum]
      rw [Finset.sum_comm]
    simp only [hsplit, hterm, Finset.sum_const_zero]
  exact hkill hf

/-- Finite samples in the prescribed open set recover the constant term
when the other exponents lie in the given finite set and are nonzero. -/
def PolynomialExponentialFinitePartSamplingStatement : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Finset (V →ₗ[ℝ] ℂ)) (_h0 : 0 ∈ S) (d : ℕ) {U : Set V} {x₀ : V},
    IsOpen U → x₀ ∈ U →
    ∃ (m : ℕ) (point : Fin m → U) (weight : Fin m → ℂ),
      (∑ j, weight j) = 1 ∧
      (∀ g, IsPolyExpWithin ((↑S : Set (V →ₗ[ℝ] ℂ)) \ {0}) d g →
        ∑ j, weight j * g (point j) = 0)

set_option maxHeartbeats 1500000 in
theorem polynomialExponentialFinitePartSampling : PolynomialExponentialFinitePartSamplingStatement := by
  classical
  intro V _ _ S h0 d U x₀ hU hx₀
  obtain ⟨m, point, weight, hsample⟩ := polynomialExponentialCoefficientSampling V S h0 d hU hx₀
  have hpone : (fun _ : V => (1 : ℂ)) ∈ polynomialFunctions V d := const_mem_pol d 1
  let a₀ : S := ⟨0, h0⟩
  let p : S → V → ℂ := Pi.single a₀ (fun _ => 1)
  have hp (a : S) : p a ∈ polynomialFunctions V d := by
    by_cases h : a = a₀
    · subst a
      simpa only [p, Pi.single_eq_same] using hpone
    · simpa only [p, Pi.single_eq_of_ne h] using (polynomialFunctions V d).zero_mem
  have hsum (x : V) : (∑ a : S, p a x * Complex.exp (a.val x)) = 1 := by
    rw [Finset.sum_eq_single a₀]
    · simp [p, a₀]
    · intro a _ hne
      simp only [p, Pi.single_eq_of_ne hne, Pi.zero_apply, zero_mul]
    · simp
  refine ⟨m, point, weight, ?_, fun g hg => ?_⟩
  · have h := hsample p hp
    change p a₀ x₀ = _ at h
    simp only [hsum, mul_one] at h
    simpa only [p, Pi.single_eq_same] using h.symm
  · exact sample_eq_zero_of_isPolyExpWithin S h0 d (fun j => (point j).val) weight x₀ hsample hg

/-- Sampling takes place in any real linear chart. Only the chart space
needs a norm, and surjectivity ensures that the pulled back proper
exponents are nonzero. -/
theorem exists_polynomialExponential_samples_in_chart
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (chart : W ≃ₗ[ℝ] V) (E : Finset (V →ₗ[ℝ] ℂ)) (hE : 0 ∉ E) (d : ℕ)
    {U : Set W} {x₀ : W} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ (m : ℕ) (point : Fin m → U) (weight : Fin m → ℂ),
      (∑ j, weight j) = 1 ∧
      ∀ f : V → ℂ, IsPolyExpWithin (↑E : Set (V →ₗ[ℝ] ℂ)) d f →
        ∑ j, weight j * f (chart (point j).val) = 0 := by
  classical
  let E' := insert 0 (E.image fun a => a.comp chart.toLinearMap)
  have h₀ : 0 ∈ E' := Finset.mem_insert_self _ _
  obtain ⟨m, point, weight, hsum, hzero⟩ :=
    polynomialExponentialFinitePartSampling W E' h₀ d hU hx₀
  refine ⟨m, point, weight, hsum, fun f hf => hzero (f ∘ chart) ?_⟩
  refine (hf.comp_linear chart.toLinearMap).mono_exponents ?_
  rintro a ⟨b, hb, rfl⟩
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb, rfl⟩), ?_⟩
  intro hz
  apply hE
  have he : b = 0 := by
    ext x
    obtain ⟨y, rfl⟩ := chart.surjective x
    exact DFunLike.congr_fun (Set.mem_singleton_iff.mp hz : b.comp chart.toLinearMap = 0) y
  rwa [← he]

/-- If the differences from the base member of a differentiable family
have only nonzero exponents in one fixed finite set, the derivative's
polynomial at exponent zero vanishes. The derivative is tested on an
open set and has a polynomial-exponential presentation there. -/
def PolynomialExponentialVanishingDerivativeStatement : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Finset (V →ₗ[ℝ] ℂ)) (h0 : 0 ∈ S) (d : ℕ) {U : Set V} {x₀ : V},
    IsOpen U → x₀ ∈ U →
  ∀ (f : ℝ → V → ℂ) (p : S → V → ℂ),
    (∀ a, p a ∈ polynomialFunctions V d) →
    (∀ᶠ t in 𝓝 (0 : ℝ),
      IsPolyExpWithin ((↑S : Set (V →ₗ[ℝ] ℂ)) \ {0}) d (fun x => f t x - f 0 x)) →
    (∀ x ∈ U, HasDerivAt (fun t => f t x) (∑ a : S, p a x * Complex.exp (a.val x)) 0) →
    p ⟨0, h0⟩ x₀ = 0

theorem polynomialExponentialVanishingDerivative :
    PolynomialExponentialVanishingDerivativeStatement := by
  classical
  intro V _ _ S h0 d U x₀ hU hx₀ f p hp hshape hderiv
  obtain ⟨m, point, weight, hsample⟩ := polynomialExponentialCoefficientSampling V S h0 d hU hx₀
  let L (g : V → ℂ) := ∑ j : Fin m, weight j * g (point j)
  have hlocal : (fun t => L (f t)) =ᶠ[𝓝 (0 : ℝ)] fun _ => L (f 0) := by
    filter_upwards [hshape] with t ht
    have h := sample_eq_zero_of_isPolyExpWithin S h0 d (fun j => (point j).val) weight x₀ hsample ht
    change (∑ j, weight j * (f t (point j) - f 0 (point j))) = 0 at h
    simp only [mul_sub, Finset.sum_sub_distrib] at h
    exact sub_eq_zero.mp h
  have hL : HasDerivAt (fun t => L (f t))
      (∑ j : Fin m, weight j * ∑ a : S, p a (point j) * Complex.exp (a.val (point j))) 0 := by
    exact HasDerivAt.fun_sum fun j _ => (hderiv (point j) (point j).property).const_mul (weight j)
  have hconst : HasDerivAt (fun t => L (f t)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (L (f 0))).congr_of_eventuallyEq hlocal
  exact (hsample p hp).trans (hL.unique hconst)

end Langlands.Analysis.PolyExpLimit
