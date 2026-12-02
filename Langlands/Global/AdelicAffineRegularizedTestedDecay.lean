import Langlands.Global.AdelicAffineRegularizedSpectralPairing
import Langlands.Analysis.SchwartzFourierOscillation
import Langlands.Analysis.HolomorphicContDiff

/-! # Tested decay of a finite regularized spectral pairing

The finite regularized sum `affineRegularizedSum` (module
`Langlands.Global.AdelicAffineRegularizedSpectralPairing`) has the shape of Delorme's regularized
pairing `ω^T` assembled from (7.9)–(7.12) of P. Delorme, *On the spectral theorem of Langlands*,
Adv. Math. 426 (2023), 109107. This file expands the regularized integral of a translated
polynomial by the binomial theorem (`negativeOrthantRegularizedIntegral_polynomialShift`) and
proves the Riemann–Lebesgue step of Delorme's Lemma 7.6 (journal p. 32) for such sums:
`AffineRegularizedTestedDecayStatement`, proved by `affineRegularizedTestedDecay`. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Global.ImaginaryAxis

section Expansion

variable {τ : Type*} [Fintype τ]

private theorem nori_eq_sum_of_subset (z : τ → ℂ) (P : MvPolynomial τ ℂ)
    {s : Finset (τ →₀ ℕ)} (hs : P.support ⊆ s) :
    negativeOrthantRegularizedIntegral z P = ∑ k ∈ s, P.coeff k * ∏ α, orthantFactor (k α) (z α) := by
  refine Finset.sum_subset hs fun k _ hk => ?_
  rw [MvPolynomial.notMem_support_iff.mp hk, zero_mul]

private theorem nori_add (z : τ → ℂ) (P R : MvPolynomial τ ℂ) :
    negativeOrthantRegularizedIntegral z (P + R) =
      negativeOrthantRegularizedIntegral z P + negativeOrthantRegularizedIntegral z R := by
  classical
  rw [nori_eq_sum_of_subset z (P + R) MvPolynomial.support_add,
    nori_eq_sum_of_subset z P (s := P.support ∪ R.support) Finset.subset_union_left,
    nori_eq_sum_of_subset z R (s := P.support ∪ R.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidAlgebra.coeff_add]
  exact add_mul _ _ _

private theorem nori_smul (z : τ → ℂ) (b : ℂ) (P : MvPolynomial τ ℂ) :
    negativeOrthantRegularizedIntegral z (b • P) = b * negativeOrthantRegularizedIntegral z P := by
  rw [nori_eq_sum_of_subset z (b • P) (s := P.support) MvPolynomial.support_smul,
    negativeOrthantRegularizedIntegral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem nori_sum {κ : Type*} (z : τ → ℂ) (s : Finset κ) (P : κ → MvPolynomial τ ℂ) :
    negativeOrthantRegularizedIntegral z (∑ k ∈ s, P k) =
      ∑ k ∈ s, negativeOrthantRegularizedIntegral z (P k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [negativeOrthantRegularizedIntegral]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, nori_add, ih]

private theorem nori_monomial (z : τ → ℂ) (k : τ →₀ ℕ) (b : ℂ) :
    negativeOrthantRegularizedIntegral z (MvPolynomial.monomial k b) =
      b * ∏ α, orthantFactor (k α) (z α) := by
  classical
  rw [nori_eq_sum_of_subset z _ (MvPolynomial.support_monomial_subset), Finset.sum_singleton]
  simp [MvPolynomial.coeff_monomial]

variable [DecidableEq τ]

/-- The translate of a polynomial expanded by the binomial theorem in every coordinate. -/
private theorem polynomialShift_eq_sum (t : τ → ℝ) (P : MvPolynomial τ ℂ) :
    polynomialShift t P = ∑ d ∈ P.support,
      ∑ j ∈ Fintype.piFinset (fun α => Finset.range (d α + 1)),
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm j)
          (P.coeff d * ∏ α, ((t α : ℂ) ^ (d α - j α) * ((d α).choose (j α) : ℂ))) := by
  classical
  rw [polynomialShift, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [add_pow, Finset.prod_univ_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun α => pow_zero _)]
  simp only [Finsupp.coe_equivFunOnFinite_symm, MvPolynomial.algebraMap_eq, map_mul, map_prod,
    map_pow, map_natCast, Finset.prod_mul_distrib]
  ring

/-- **Binomial expansion of the regularized integral of a translate**: the translated
polynomial contributes a polynomial in the translation times a fixed product of
one-variable factors. -/
theorem negativeOrthantRegularizedIntegral_polynomialShift (z : τ → ℂ) (t : τ → ℝ)
    (P : MvPolynomial τ ℂ) :
    negativeOrthantRegularizedIntegral z (polynomialShift t P) =
      ∑ d ∈ P.support, ∑ j ∈ Fintype.piFinset (fun α => Finset.range (d α + 1)),
        (P.coeff d * ∏ α, ((t α : ℂ) ^ (d α - j α) * ((d α).choose (j α) : ℂ))) *
          ∏ α, orthantFactor (j α) (z α) := by
  rw [polynomialShift_eq_sum, nori_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [nori_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [nori_monomial]
  rfl

end Expansion

section Decay

variable {n : ℕ} {I : Type*} [Fintype I] {σ : I → Type*} [∀ i, Fintype (σ i)]

local notation "Spectral" => (Fin n → ℂ)

/-- The real part of a complex-linear form at a real vector, in coordinates. -/
private theorem re_linear_ofReal (L : Spectral →ₗ[ℂ] ℂ) (x : Fin n → ℝ) :
    (L (fun j => (x j : ℂ))).re = ∑ j, x j * (L (Pi.single j 1)).re := by
  have hv : (fun j => (x j : ℂ)) = ∑ j, (x j : ℂ) • (Pi.single j 1 : Spectral) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- A complex-linear form that is real on real vectors, evaluated on the imaginary slice. -/
private theorem linear_imaginarySlice (L : Spectral →ₗ[ℂ] ℂ)
    (hL : ∀ x : Fin n → ℝ, (L (fun j => (x j : ℂ))).im = 0) (x : Fin n → ℝ) :
    L (imaginarySlice x) = ((∑ j, x j * (L (Pi.single j 1)).re : ℝ) : ℂ) * Complex.I := by
  have hs : imaginarySlice x = Complex.I • fun j => (x j : ℂ) := by
    ext j
    simp [imaginarySlice]
  have hval : L (fun j => (x j : ℂ)) = ((L (fun j => (x j : ℂ))).re : ℂ) :=
    Complex.ext (by simp) (by simp [hL x])
  rw [hs, map_smul, smul_eq_mul, hval, re_linear_ofReal, mul_comm]

/-- The binomial expansion of the finite regularized sum, term by term. -/
private theorem affineRegularizedSum_eq_sum [∀ i, DecidableEq (σ i)]
    (a : ∀ i, σ i → Spectral → ℂ) (c : I → Spectral → ℂ)
    (t : ∀ i, σ i → ℝ) (p : ∀ i, MvPolynomial (σ i) ℂ) (s : Spectral) :
    affineRegularizedSum a c t p s = ∑ i, ∑ d ∈ (p i).support,
      ∑ j ∈ Fintype.piFinset (fun α => Finset.range (d α + 1)),
        ((p i).coeff d * ∏ α, ((t i α : ℂ) ^ (d α - j α) * ((d α).choose (j α) : ℂ))) *
          (c i s * (Complex.exp (∑ α, (t i α : ℂ) * a i α s) *
            ∏ α, orthantFactor (j α) (a i α s))) := by
  unfold affineRegularizedSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negativeOrthantRegularizedIntegral_polynomialShift, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- A coefficient that is a polynomial in weights bounded by a multiple of the scale, times a
unimodular exponential, is bounded by a power of the scale. -/
private theorem norm_binomialWeight_le {τ : Type*} [Fintype τ] (q : ℂ) (d j : τ → ℕ)
    (t : τ → ℝ) (b : τ → ℂ) (hb : ∀ α, (b α).re = 0) {B r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ α, |t α| ≤ B * r) :
    ‖(q * ∏ α, ((t α : ℂ) ^ (d α - j α) * ((d α).choose (j α) : ℂ))) *
        Complex.exp (∑ α, (t α : ℂ) * b α)‖ ≤
      (‖q‖ * ∏ α, (|B| ^ (d α - j α) * ((d α).choose (j α) : ℝ))) * r ^ (∑ α, (d α - j α)) := by
  have hexp : ‖Complex.exp (∑ α, (t α : ℂ) * b α)‖ = 1 := by
    rw [Complex.norm_exp, Complex.re_sum]
    simp [hb]
  rw [norm_mul, hexp, mul_one, norm_mul, norm_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg q)
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun α _ => norm_nonneg _) fun α _ => ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs]
  have hle : |t α| ≤ |B| * r := (ht α).trans (mul_le_mul_of_nonneg_right (le_abs_self B) hr)
  calc |t α| ^ (d α - j α) * ((d α).choose (j α) : ℝ)
      ≤ (|B| * r) ^ (d α - j α) * ((d α).choose (j α) : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle _) (Nat.cast_nonneg _)
    _ = |B| ^ (d α - j α) * ((d α).choose (j α) : ℝ) * r ^ (d α - j α) := by ring

/-- A finite product of complex-differentiable functions is complex-differentiable. -/
private theorem differentiableOn_finsetProd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {κ : Type*} (u : Finset κ) {f : κ → E → ℂ} {D : Set E}
    (hf : ∀ k ∈ u, DifferentiableOn ℂ (f k) D) :
    DifferentiableOn ℂ (fun s => ∏ k ∈ u, f k s) D := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiableOn_const 1
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- The imaginary slice in Euclidean coordinates, as a continuous real-linear map. -/
private def euclideanImaginarySlice (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => imaginarySlice (WithLp.ofLp y)
      map_add' := fun y z => by
        ext j
        simp [imaginarySlice, mul_add]
      map_smul' := fun r y => by
        ext j
        simp [imaginarySlice]
        ring }

private theorem euclideanImaginarySlice_apply (y : EuclideanSpace ℝ (Fin n)) :
    euclideanImaginarySlice n y = imaginarySlice (WithLp.ofLp y) := rfl

/-- **Tested decay of a finite regularized spectral pairing** (the Riemann–Lebesgue step in
Delorme 2023, Lemma 7.6). Let `a i α s = lin i α s + b i α` with complex-linear parts `lin i α`
real on real vectors and purely imaginary constants `b i α`, let the coefficients `c i` be
holomorphic on an open set `W`, and let the weights `t T i α` be eventually bounded by
`B * r T` along a filter `l`, where the scale `r T` tends to `+∞`. Suppose there is `κ > 0`
such that, eventually along `l`, for every `i` some real vector `x` with sup norm at most `1`
satisfies `κ * r T ≤ |∑ α, t T i α * Re (lin i α x)|`. Then for every smooth compactly
supported real function `β` on `ℝⁿ` whose topological support is mapped by the imaginary slice
into `W` and off the hyperplanes `a i α = 0`, the Lebesgue integral of `β` times the finite
regularized sum with weights `t T` on the imaginary slice tends to zero along `l`. -/
def AffineRegularizedTestedDecayStatement : Prop :=
  ∀ {A : Type*} (lin : ∀ i, σ i → Spectral →ₗ[ℂ] ℂ) (b : ∀ i, σ i → ℂ)
    (c : I → Spectral → ℂ) (p : ∀ i, MvPolynomial (σ i) ℂ) (W : Set Spectral)
    (l : Filter A) (r : A → ℝ) (t : A → ∀ i, σ i → ℝ) (β : (Fin n → ℝ) → ℝ),
    let a (i : I) (α : σ i) (s : Spectral) := lin i α s + b i α
    IsOpen W → (∀ i, DifferentiableOn ℂ (c i) W) →
    (∀ i α (x : Fin n → ℝ), (lin i α (fun j => (x j : ℂ))).im = 0) →
    (∀ i α, (b i α).re = 0) →
    Tendsto r l atTop →
    (∃ B : ℝ, ∀ᶠ T in l, ∀ i α, |t T i α| ≤ B * r T) →
    (∃ κ : ℝ, 0 < κ ∧ ∀ᶠ T in l, ∀ i, ∃ x : Fin n → ℝ, ‖x‖ ≤ 1 ∧
      κ * r T ≤ |∑ α, t T i α * (lin i α (fun j => (x j : ℂ))).re|) →
    ContDiff ℝ ∞ β → HasCompactSupport β →
    (∀ x ∈ tsupport β, imaginarySlice x ∈ W ∧ ∀ i α, a i α (imaginarySlice x) ≠ 0) →
    Tendsto (fun T => ∫ x, β x • affineRegularizedSum a c (t T) p (imaginarySlice x)) l (𝓝 0)

set_option maxHeartbeats 1600000 in
/-- Expand each summand binomially, write the exponential on the imaginary slice as a Fourier
phase times a unimodular constant, and apply `schwartzFourierOscillation` to every term in
Euclidean coordinates. -/
theorem affineRegularizedTestedDecay :
    AffineRegularizedTestedDecayStatement (n := n) (σ := σ) := by
  classical
  intro A lin b c p W l r t β a hW hc hreal hb hr hBt hosc hβ hβcpt hβs
  obtain ⟨B, hB⟩ := hBt
  obtain ⟨κ, hκ, hosc⟩ := hosc
  let S := euclideanImaginarySlice n
  have ha (i : I) (α : σ i) : Differentiable ℂ (a i α) :=
    (lin i α).toContinuousLinearMap.differentiable.add_const _
  -- the open set on which the amplitudes are smooth
  let U : Set (EuclideanSpace ℝ (Fin n)) := S ⁻¹' W ∩ ⋂ i, ⋂ α, {y | a i α (S y) ≠ 0}
  have hU : IsOpen U :=
    (hW.preimage S.continuous).inter (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite
      fun α => isOpen_ne_fun ((ha i α).continuous.comp S.continuous) continuous_const)
  -- the test function in Euclidean coordinates
  let βc : EuclideanSpace ℝ (Fin n) → ℂ := fun y => (β (WithLp.ofLp y) : ℂ)
  have hβc : ContDiff ℝ ∞ βc :=
    Complex.ofRealCLM.contDiff.comp (hβ.comp PiLp.contDiff_ofLp)
  have hβcc : HasCompactSupport βc :=
    (hβcpt.comp_isClosedEmbedding
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.isClosedEmbedding).comp_left
      Complex.ofReal_zero
  have hβcs : tsupport βc ⊆ U := by
    have hsub : tsupport βc ⊆ WithLp.ofLp ⁻¹' tsupport β := by
      refine closure_minimal (fun z hz => subset_tsupport _ ?_)
        ((isClosed_tsupport β).preimage (PiLp.continuous_ofLp 2 _))
      simpa [βc] using hz
    intro y hy
    obtain ⟨hyW, hya⟩ := hβs _ (hsub hy)
    exact ⟨hyW, mem_iInter.2 fun i => mem_iInter.2 fun α => hya i α⟩
  -- the amplitudes
  let g (i : I) (j : σ i → ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℂ :=
    c i (S y) * ∏ α, orthantFactor (j α) (a i α (S y))
  have hg (i : I) (j : σ i → ℕ) : ContDiffOn ℝ ∞ (g i j) U := by
    let D : Set Spectral := W ∩ ⋂ α, {s | a i α s ≠ 0}
    have hD : IsOpen D := hW.inter (isOpen_iInter_of_finite fun α =>
      isOpen_ne_fun (ha i α).continuous continuous_const)
    have hdiff : DifferentiableOn ℂ (fun s => c i s * ∏ α, orthantFactor (j α) (a i α s)) D := by
      refine ((hc i).mono inter_subset_left).mul ?_
      refine differentiableOn_finsetProd Finset.univ fun α _ s hs => ?_
      have hs' : a i α s ≠ 0 := mem_iInter.1 hs.2 α
      exact ((hasDerivAt_orthantFactor hs' (j α)).differentiableAt.comp s
        ((ha i α) s)).differentiableWithinAt
    refine ((Langlands.Analysis.contDiffOn_of_differentiableOn hD hdiff).restrict_scalars ℝ).comp
      S.contDiff.contDiffOn fun y hy => ?_
    exact ⟨hy.1, mem_iInter.2 fun α => mem_iInter.1 (mem_iInter.1 hy.2 i) α⟩
  -- the Fourier phases
  let R (i : I) (α : σ i) (j : Fin n) : ℝ := (lin i α (Pi.single j 1)).re
  let ξ (i : I) (T : A) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j => (2 * Real.pi)⁻¹ * ∑ α, t T i α * R i α j)
  have hphase (i : I) (T : A) (x : Fin n → ℝ) :
      ∑ α, t T i α * ∑ j, x j * R i α j =
        2 * Real.pi * inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (ξ i T) := by
    have hπ : (2 * Real.pi) ≠ 0 := by positivity
    simp only [ξ, PiLp.inner_apply, Real.inner_apply]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  have hexp (i : I) (T : A) (y : EuclideanSpace ℝ (Fin n)) :
      Complex.exp (∑ α, (t T i α : ℂ) * a i α (S y)) =
        Complex.exp (((2 * Real.pi * inner ℝ y (ξ i T) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (∑ α, (t T i α : ℂ) * b i α) := by
    rw [← Complex.exp_add]
    congr 1
    have hsum : ∑ α, (t T i α : ℂ) * a i α (S y) =
        ((∑ α, t T i α * ∑ j, (WithLp.ofLp y) j * R i α j : ℝ) : ℂ) * Complex.I +
          ∑ α, (t T i α : ℂ) * b i α := by
      simp only [a, S, R, euclideanImaginarySlice_apply, linear_imaginarySlice _ (hreal _ _)]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      ring
    rw [hsum, hphase, WithLp.toLp_ofLp]
  -- coefficients and terms
  let K (i : I) (d : σ i →₀ ℕ) (j : σ i → ℕ) (T : A) : ℂ :=
    ((p i).coeff d * ∏ α, ((t T i α : ℂ) ^ (d α - j α) * ((d α).choose (j α) : ℂ))) *
      Complex.exp (∑ α, (t T i α : ℂ) * b i α)
  let h (i : I) (j : σ i → ℕ) (T : A) (y : EuclideanSpace ℝ (Fin n)) : ℂ :=
    Complex.exp (((2 * Real.pi * inner ℝ y (ξ i T) : ℝ) : ℂ) * Complex.I) * (βc y * g i j y)
  have hpt (T : A) (y : EuclideanSpace ℝ (Fin n)) :
      β (WithLp.ofLp y) • affineRegularizedSum a c (t T) p (imaginarySlice (WithLp.ofLp y)) =
        ∑ i, ∑ d ∈ (p i).support, ∑ j ∈ Fintype.piFinset (fun α => Finset.range (d α + 1)),
          K i d j T * h i j T y := by
    rw [affineRegularizedSum_eq_sum, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have he := hexp i T y
    simp only [S, euclideanImaginarySlice_apply] at he
    simp only [K, h, g, βc, S, euclideanImaginarySlice_apply, he]
    ring
  have hint (i : I) (j : σ i → ℕ) (T : A) : Integrable (h i j T) := by
    have hF : Continuous (fun y => βc y * g i j y) := by
      refine ContinuousOn.continuous_of_tsupport_subset ?_ hU ?_
      · exact hβc.continuous.continuousOn.mul (hg i j).continuousOn
      · exact tsupport_mul_subset_left.trans hβcs
    have hFc : HasCompactSupport (fun y => βc y * g i j y) := hβcc.mul_right
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact (Complex.continuous_exp.comp (by fun_prop)).mul hF
    · exact hFc.mul_left
  have hrepr (T : A) : ∫ x, β x • affineRegularizedSum a c (t T) p (imaginarySlice x) =
      ∑ i, ∑ d ∈ (p i).support, ∑ j ∈ Fintype.piFinset (fun α => Finset.range (d α + 1)),
        K i d j T * ∫ y, h i j T y := by
    calc ∫ x, β x • affineRegularizedSum a c (t T) p (imaginarySlice x)
        = ∫ y : EuclideanSpace ℝ (Fin n),
            β (WithLp.ofLp y) • affineRegularizedSum a c (t T) p (imaginarySlice (WithLp.ofLp y)) :=
          ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
            (fun x => β x • affineRegularizedSum a c (t T) p (imaginarySlice x))).symm
      _ = ∫ y, ∑ i, ∑ d ∈ (p i).support,
            ∑ j ∈ Fintype.piFinset (fun α => Finset.range (d α + 1)), K i d j T * h i j T y := by
          congr 1
          funext y
          exact hpt T y
      _ = _ := by
          rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun d _ =>
            integrable_finsetSum _ fun j _ => (hint i j T).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun d _ => integrable_finsetSum _ fun j _ =>
            (hint i j T).const_mul _]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [integral_finsetSum _ fun j _ => (hint i j T).const_mul _]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact integral_const_mul _ _
  -- growth of the phases
  let Φ : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))
  have hκ' : 0 < κ / (2 * Real.pi * (‖Φ‖ + 1)) := by positivity
  have hξ : ∀ᶠ T in l, ∀ i, κ / (2 * Real.pi * (‖Φ‖ + 1)) * r T ≤ ‖ξ i T‖ := by
    filter_upwards [hosc] with T hT i
    obtain ⟨x, hx1, hxκ⟩ := hT i
    have h1 : ∑ α, t T i α * (lin i α (fun j => (x j : ℂ))).re =
        2 * Real.pi * inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (ξ i T) := by
      rw [← hphase]
      simp only [R, re_linear_ofReal]
    have h2 : |inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (ξ i T)| ≤
        (‖Φ‖ + 1) * ‖ξ i T‖ := by
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      calc ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n))‖ = ‖Φ x‖ := rfl
        _ ≤ ‖Φ‖ * ‖x‖ := Φ.le_opNorm x
        _ ≤ ‖Φ‖ * 1 := mul_le_mul_of_nonneg_left hx1 (norm_nonneg _)
        _ ≤ ‖Φ‖ + 1 := by linarith
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hxκ
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    calc κ * r T ≤ 2 * Real.pi * |inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (ξ i T)| :=
          hxκ
      _ ≤ 2 * Real.pi * ((‖Φ‖ + 1) * ‖ξ i T‖) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ‖ξ i T‖ * (2 * Real.pi * (‖Φ‖ + 1)) := by ring
  -- each term tends to zero
  have hterm (i : I) (d : σ i →₀ ℕ) (j : σ i → ℕ) :
      Tendsto (fun T => K i d j T * ∫ y, h i j T y) l (𝓝 0) := by
    have hK : ∀ᶠ T in l, ‖K i d j T‖ ≤
        (‖(p i).coeff d‖ * ∏ α, (|B| ^ (d α - j α) * ((d α).choose (j α) : ℝ))) *
          r T ^ (∑ α, (d α - j α)) := by
      filter_upwards [hB, hr.eventually (eventually_ge_atTop 0)] with T hT hr0
      exact norm_binomialWeight_le _ _ _ _ _ (hb i) hr0 (hT i)
    have hB0 : 0 ≤ ‖(p i).coeff d‖ * ∏ α, (|B| ^ (d α - j α) * ((d α).choose (j α) : ℝ)) :=
      mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun α _ => by positivity)
    have key := Langlands.Analysis.schwartzFourierOscillation (ι := Unit) l r U βc
      (fun _ => g i j) (fun _ => ξ i) (fun _ => K i d j) hU hβc hβcc hβcs (fun _ => hg i j) hr
      (fun _ => ⟨_, _, _, hκ', hB0, (hξ.and hK).mono fun T hT => ⟨hT.1 i, hT.2⟩⟩)
    simpa only [Fintype.sum_unique, h] using key
  have hsum : Tendsto (fun T => ∑ i, ∑ d ∈ (p i).support,
      ∑ j ∈ Fintype.piFinset (fun α => Finset.range (d α + 1)), K i d j T * ∫ y, h i j T y)
      l (𝓝 0) := by
    have := tendsto_finsetSum Finset.univ fun i _ =>
      tendsto_finsetSum (p i).support fun d _ =>
        tendsto_finsetSum (Fintype.piFinset fun α => Finset.range (d α + 1)) fun j _ =>
          hterm i d j
    simpa only [Finset.sum_const_zero] using this
  exact hsum.congr fun T => (hrepr T).symm

end Decay

end Langlands.Global.ImaginaryAxis
