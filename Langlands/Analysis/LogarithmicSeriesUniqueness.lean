import Langlands.Analysis.ExponentialPolynomialSeriesUniqueness
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Uniqueness of logarithmic exponential-polynomial series on real half-planes -/

noncomputable section

open Filter Polynomial Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι : Type*}

/-- The exponents lie in finitely many translates of the nonnegative integer
multi-indices. -/
def HasLogarithmicExponentShiftCover (K : Set (ι → ℂ)) : Prop :=
  ∃ B : Finset (ι → ℂ), ∀ η ∈ K, ∃ μ ∈ B, ∃ n : ι → ℕ, η = fun i => μ i + (n i : ℂ)

variable [Fintype ι]

/-- Evaluate a tuple of exponents on the real logarithmic coordinates. -/
def logarithmicExponentEvaluation (η : ι → ℂ) : (ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ i, η i * (x i : ℂ)
  map_add' x y := by
    simp only [Pi.add_apply, Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
  map_smul' t x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.ofReal_mul,
      Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

theorem HasLogarithmicExponentShiftCover.countable {K : Set (ι → ℂ)}
    (hK : HasLogarithmicExponentShiftCover K) : K.Countable := by
  obtain ⟨B, hB⟩ := hK
  let T (μ : B) : Set (ι → ℂ) := range fun n : ι → ℕ => fun i => μ.val i + (n i : ℂ)
  refine (countable_iUnion (fun μ => countable_range (f := fun n : ι → ℕ =>
    fun i => μ.val i + (n i : ℂ)) : ∀ μ : B, (T μ).Countable)).mono ?_
  intro η hη
  obtain ⟨μ, hμ, n, rfl⟩ := hB η hη
  exact mem_iUnion.mpr ⟨⟨μ, hμ⟩, n, rfl⟩

theorem HasLogarithmicExponentShiftCover.finite_superlevel {K : Set (ι → ℂ)}
    (hK : HasLogarithmicExponentShiftCover K) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (b : ℝ) :
    {η ∈ K | b ≤ (-(logarithmicExponentEvaluation η v)).re}.Finite := by
  classical
  obtain ⟨B, hB⟩ := hK
  choose N hN using fun (μ : ι → ℂ) (i : ι) =>
    exists_nat_gt (((-(logarithmicExponentEvaluation μ v)).re - b) / v i)
  let T (μ : ι → ℂ) := (Fintype.piFinset (fun i => Finset.range (N μ i))).image
    (fun n i => μ i + (n i : ℂ))
  refine (B.biUnion T).finite_toSet.subset ?_
  intro η hη
  obtain ⟨μ, hμ, n, rfl⟩ := hB η hη.1
  refine Finset.mem_biUnion.mpr ⟨μ, hμ, Finset.mem_image.mpr ⟨n, ?_, rfl⟩⟩
  have he :
      (-(logarithmicExponentEvaluation (fun i => μ i + (n i : ℂ)) v)).re =
        (-(logarithmicExponentEvaluation μ v)).re - ∑ i, (n i : ℝ) * v i := by
    change (-(∑ i, (μ i + (n i : ℂ)) * (v i : ℂ))).re =
      (-(∑ i, μ i * (v i : ℂ))).re - ∑ i, (n i : ℝ) * v i
    simp only [add_mul, Finset.sum_add_distrib, Complex.neg_re, Complex.add_re, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, mul_zero, sub_zero]
    ring
  have hsum : ∑ i, (n i : ℝ) * v i ≤ (-(logarithmicExponentEvaluation μ v)).re - b := by
    have hb := hη.2
    rw [he] at hb
    linarith
  refine Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_
  have hni : (n i : ℝ) * v i ≤ ∑ j, (n j : ℝ) * v j :=
    Finset.single_le_sum (fun j _ => mul_nonneg (Nat.cast_nonneg _) (hv j).le) (Finset.mem_univ _)
  exact_mod_cast ((le_div_iff₀ (hv i)).mpr (hni.trans hsum)).trans_lt (hN μ i)

private theorem exists_positive_separating_logarithmicDirection {K : Set (ι → ℂ)}
    (hK : K.Countable) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ InjOn (fun η => logarithmicExponentEvaluation η v) K := by
  classical
  let D : Set ((ι → ℂ) × (ι → ℂ)) := {q ∈ K ×ˢ K | q.1 ≠ q.2}
  let : Countable D := ((hK.prod hK).mono (show D ⊆ K ×ˢ K from fun _ h => h.1)).to_subtype
  let L (q : D) : (ι → ℝ) →ₗ[ℝ] ℂ :=
    logarithmicExponentEvaluation q.val.1 - logarithmicExponentEvaluation q.val.2
  let U (q : D) : Set (ι → ℝ) := {v | L q v ≠ 0}
  have hopen (q : D) : IsOpen (U q) :=
    isOpen_ne_fun (L q).continuous_of_finiteDimensional continuous_const
  have hdense (q : D) : Dense (U q) := by
    have hU : U q = ((L q).ker : Set (ι → ℝ))ᶜ := by
      ext v
      rfl
    rw [hU, ← interior_eq_empty_iff_dense_compl]
    by_contra hn
    have htop := (L q).ker.eq_top_of_nonempty_interior' (nonempty_iff_ne_empty.mpr hn)
    apply q.property.2
    funext i
    let e : ι → ℝ := Pi.single i 1
    have he (η : ι → ℂ) : logarithmicExponentEvaluation η e = η i := by
      change (∑ j, η j * (e j : ℂ)) = _
      rw [Finset.sum_eq_single i]
      · simp [e]
      · intro j _ hj
        simp [e, Pi.single_eq_of_ne hj]
      · exact fun h => (h (Finset.mem_univ _)).elim
    have hz : L q e = 0 := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top)
    change logarithmicExponentEvaluation q.val.1 e - logarithmicExponentEvaluation q.val.2 e = 0 at hz
    rw [he, he] at hz
    exact sub_eq_zero.mp hz
  let C : Set (ι → ℝ) := {v | ∀ i, 0 < v i}
  have hC : IsOpen C := by
    have he : C = ⋂ i, {v : ι → ℝ | 0 < v i} := by ext v; simp [C]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  obtain ⟨v, hvg, hv⟩ := (dense_iInter_of_isOpen hopen hdense).exists_mem_open hC
    ⟨fun _ => 1, fun _ => zero_lt_one⟩
  refine ⟨v, hv, fun η hη μ hμ he => ?_⟩
  by_contra hne
  let q : D := ⟨(η, μ), ⟨hη, hμ⟩, hne⟩
  have hq : L q v ≠ 0 := mem_iInter.mp hvg q
  exact hq (sub_eq_zero.mpr he)

private def logarithmicAffineRayPolynomial (p : MvPolynomial ι ℂ) (x v : ι → ℝ) : ℂ[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (x i : ℂ) + C (v i : ℂ) * Polynomial.X) p

omit [Fintype ι] in
private theorem natDegree_logarithmicAffineRayPolynomial_le
    (p : MvPolynomial ι ℂ) (x v : ι → ℝ) :
    (logarithmicAffineRayPolynomial p x v).natDegree ≤ p.totalDegree := by
  change (p.eval₂ C _).natDegree ≤ p.totalDegree
  rw [MvPolynomial.eval₂_eq]
  refine natDegree_sum_le_of_forall_le _ _ fun n hn => ?_
  refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun i _ => ?_).trans (MvPolynomial.le_totalDegree hn)
  calc
    _ ≤ n i * 1 := by
      apply natDegree_pow_le_of_le
      rw [natDegree_C_add]
      exact (natDegree_C_mul_le _ _).trans natDegree_X_le
    _ = _ := Nat.mul_one _

omit [Fintype ι] in
private theorem eval_logarithmicAffineRayPolynomial
    (p : MvPolynomial ι ℂ) (x v : ι → ℝ) (t : ℝ) :
    (logarithmicAffineRayPolynomial p x v).eval (t : ℂ) =
      p.eval (fun i => ((x + t • v) i : ℂ)) := by
  change Polynomial.evalRingHom (t : ℂ) (MvPolynomial.eval₂Hom C _ p) = _
  rw [MvPolynomial.map_eval₂Hom]
  have hconst : (Polynomial.evalRingHom (t : ℂ)).comp Polynomial.C = RingHom.id ℂ :=
    RingHom.ext fun _ => eval_C
  simp only [hconst, Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_X, map_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  exact congrArg (fun c => MvPolynomial.eval c p) (funext fun i => by ring)

/-- The real values of the coefficient polynomials are uniquely determined by the
absolute series on a product of negative real half-lines. -/
theorem eval_eq_zero_of_hasSum_logarithmicPolynomial_zero
    (p : (ι → ℂ) → MvPolynomial ι ℂ) (d : ℕ) (r : ι → ℝ)
    (hcover : HasLogarithmicExponentShiftCover {η | p η ≠ 0})
    (hdegree : ∀ η, (p η).totalDegree ≤ d)
    (hs : ∀ x : ι → ℝ, (∀ i, x i < r i) →
      let term (η : ι → ℂ) := (p η).eval (fun i => (x i : ℂ)) *
        Complex.exp (logarithmicExponentEvaluation η x)
      (Summable fun η => ‖term η‖) ∧ HasSum term 0) :
    ∀ η (x : ι → ℝ), (p η).eval (fun i => (x i : ℂ)) = 0 := by
  obtain ⟨v, hv, hinj⟩ := exists_positive_separating_logarithmicDirection hcover.countable
  intro μ x
  let z (η : ι → ℂ) := logarithmicExponentEvaluation η (-v)
  let q (η : ι → ℂ) := C (Complex.exp (logarithmicExponentEvaluation η x)) *
    logarithmicAffineRayPolynomial (p η) x (-v)
  have hsupport (η : ι → ℂ) (hη : q η ≠ 0) : p η ≠ 0 := by
    intro he
    exact hη (by simp [q, logarithmicAffineRayPolynomial, he])
  have hfinite : HasFiniteExponentSuperlevels q z := by
    intro b
    refine (hcover.finite_superlevel hv b).subset fun η hη => ⟨hsupport η hη.1, ?_⟩
    simpa only [z, map_neg] using hη.2
  have hz : InjOn z {η | q η ≠ 0} := by
    intro η hη κ hκ h
    apply hinj (hsupport η hη) (hsupport κ hκ)
    simpa only [z, map_neg, neg_inj] using h
  have hdeg (η : ι → ℂ) : (q η).natDegree ≤ d :=
    (natDegree_C_mul_le _ _).trans
      ((natDegree_logarithmicAffineRayPolynomial_le _ _ _).trans (hdegree η))
  have hterm (t : ℝ) (η : ι → ℂ) :
      (q η).eval (t : ℂ) * Complex.exp (z η * (t : ℂ)) =
        (p η).eval (fun i => ((x + t • (-v)) i : ℂ)) *
          Complex.exp (logarithmicExponentEvaluation η (x + t • (-v))) := by
    simp only [q, z, eval_mul, eval_C, eval_logarithmicAffineRayPolynomial, map_add, map_smul,
      Complex.real_smul, Complex.exp_add]
    rw [mul_comm (t : ℂ)]
    ring
  have hinside : ∀ᶠ t : ℝ in atTop, ∀ i, (x + t • (-v)) i < r i :=
    eventually_all.mpr fun i => (eventually_gt_atTop ((x i - r i) / v i)).mono fun t ht => by
      change x i + t * (-v i) < r i
      have h := (div_lt_iff₀ (hv i)).mp ht
      linarith
  have he := eq_zero_of_eventually_hasSum_exponentialPolynomial_zero q z d hfinite hz hdeg
    (hinside.mono fun t ht => by simpa only [hterm] using hs (x + t • (-v)) ht) μ
  have h0 := hterm 0 μ
  simp only [he, eval_zero, zero_mul, zero_smul, add_zero] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_right (Complex.exp_ne_zero _)

end Langlands.Analysis
