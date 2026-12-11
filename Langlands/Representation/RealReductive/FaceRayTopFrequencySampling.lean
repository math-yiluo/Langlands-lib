import Langlands.Representation.RealReductive.FaceExpansionRayLimit

/-! # Sampling from the frequencies of the highest neutral coefficients -/

open Filter Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

private theorem tendsto_eval_div_pow (p : ℂ[X]) {d : ℕ} (hp : p.natDegree ≤ d) :
    Tendsto (fun t : ℝ => p.eval (t : ℂ) / (t : ℂ) ^ d) atTop (𝓝 (p.coeff d)) := by
  have hInv : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
  have hzero : (reflect d p).eval 0 = p.coeff d := by
    rw [← coeff_zero_eq_eval_zero, coeff_reflect, revAt_zero]
  rw [← hzero]
  refine (((reflect d p).continuous.tendsto 0).comp hInv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  let _ := invertibleOfNonzero ht'
  have he := eval₂_reflect_mul_pow (RingHom.id ℂ) (t : ℂ) d p hp
  rw [eval₂_id, eval₂_id, invOf_eq_inv] at he
  exact (eq_div_iff (pow_ne_zero d ht')).mpr he

private theorem tendsto_phase_mul_zero {g : ℝ → ℂ} (hg : Tendsto g atTop (𝓝 0))
    {z : ℂ} (hz : z.re = 0) :
    Tendsto (fun t : ℝ => g t * Complex.exp (z * (t : ℂ))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [norm_mul, Complex.norm_exp, Complex.mul_re, hz] using
    tendsto_zero_iff_norm_tendsto_zero.mp hg

private theorem eventually_rayExpansion
    (E : CoefficientExpansion P (FaceParameters P)) {f : G → ℂ} (hE : E.IsFaceExpansion f)
    (a : FaceParameters P) {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) :
    ∀ᶠ t : ℝ in atTop,
      (Summable fun ν => ‖(E.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ))‖) ∧
      HasSum (fun ν => (E.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ)))
        (normalizedFaceValue f a H t) := by
  obtain ⟨r, _, hr⟩ := hE a.1 a.2.1 a.2.2
  have hray : ∀ᶠ t : ℝ in atTop, ∀ α ∈ P.positiveRoots, r < α (t • H) :=
    P.positiveRoots_finite.eventually_all.mpr fun α hα =>
      (eventually_gt_atTop (r / α H)).mono fun t ht => by
        simpa only [map_smul, smul_eq_mul] using (div_lt_iff₀ (hH α hα)).mp ht
  filter_upwards [hray] with t ht
  obtain ⟨habs, hsum⟩ := hr (t • H) ht
  have hterm (ν : P.ComplexDual) :
      Complex.exp (↑(P.rho H * t) : ℂ) * E.term ν a (t • H) =
        (E.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ)) := by
    rw [term, eval_rayPolynomial, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    ring
  constructor
  · simp_rw [← hterm, norm_mul]
    exact habs.mul_left _
  · simp_rw [← hterm, normalizedFaceValue]
    exact hsum.mul_left _

/-- In the highest neutral degree, the common finite set need only contain
the frequencies of the coefficients at that degree. -/
def FaceRayTopFrequencySamplingStatement : Prop :=
  ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
    ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
      Set.InjOn (fun ν : P.ComplexDual => ν H) B → ∀ μ : B,
      ∃ (S : Finset ℝ) (w : S → ℂ),
        ∀ (E : CoefficientExpansion P (FaceParameters P)) (f : G → ℂ),
          E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
          (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) →
          ∀ (a : FaceParameters P) (d : ℕ),
            (∀ ν ∈ E.neutralExponents H, (E.rayPolynomial ν a H).natDegree ≤ d) →
            (∀ ν ∈ E.neutralExponents H, ν ∉ B → (E.rayPolynomial ν a H).coeff d = 0) →
            Tendsto (fun t : ℝ => Complex.exp (-μ.val H * (t : ℂ)) *
              ∑ j : S, w j * (normalizedFaceValue f a H (t + j.val) / (↑(t + j.val) : ℂ) ^ d))
                atTop (𝓝 ((E.rayPolynomial μ.val a H).coeff d))

set_option maxHeartbeats 1000000 in
theorem faceRayTopFrequencySampling : FaceRayTopFrequencySamplingStatement (P := P) := by
  classical
  intro H hH B hB hre hsep μ
  let _ := hB.fintype
  obtain ⟨S, w, hsample⟩ := Langlands.Analysis.faceRayCoefficientExtraction
    (fun ν : B => ν.val H) (fun ν η he => Subtype.ext (hsep ν.property η.property he))
    (fun ν => hre ν.val ν.property) μ
  refine ⟨S, w, ?_⟩
  intro E f hE hfin hle a d hd hsupp
  obtain ⟨hneut, δ, hδ, hgap⟩ := E.finite_neutralExponents_and_realPart_gap hfin hH hle
  let C := E.neutralExponents H \ B
  let rest : Set P.ComplexDual := {ν ∈ E.exponents | ν ∉ B ∪ C}
  let _ := (hneut.sdiff (t := B)).fintype
  have hdis : Disjoint B C := Set.disjoint_left.mpr fun _ h hC => hC.2 h
  have hdisRest : Disjoint (B ∪ C) rest := Set.disjoint_left.mpr fun _ h hrest => hrest.2 h
  let p (ν : P.ComplexDual) := E.rayPolynomial ν a H
  let phase (ν : P.ComplexDual) (t : ℝ) := Complex.exp (ν H * (t : ℂ))
  let term (ν : P.ComplexDual) (t : ℝ) := (p ν).eval (t : ℂ) * phase ν t
  let residual (t : ℝ) := ∑' ν : rest, term ν.val t
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (eventually_rayExpansion E hE a hH)
  have hresidual : Tendsto residual atTop (𝓝 0) :=
    Langlands.Analysis.tendsto_tsum_exponentialPolynomialTail
      (fun ν : rest => p ν.val) (fun ν => ν.val H) E.degreeBound t₀ hδ
      (fun ν => E.natDegree_rayPolynomial_le ν.val a H)
      (fun ν => (hgap ν.val ν.property.1).resolve_left fun hn =>
        ν.property.2 (by
          by_cases h : ν.val ∈ B
          · exact Or.inl h
          · exact Or.inr ⟨hn, h⟩))
      (fun j => (ht₀ (t₀ + (j.val : ℝ)) (by simp)).1.subtype rest)
  have hseries : ∀ᶠ t : ℝ in atTop,
      normalizedFaceValue f a H t = (∑ ν : B, term ν.val t) + (∑ ν : C, term ν.val t) + residual t := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have hs := (ht₀ t ht).2
    have hsupport : Function.support (fun ν => term ν t) ⊆ (B ∪ C) ∪ rest := by
      intro ν hν
      by_cases h : ν ∈ B ∪ C
      · exact Or.inl h
      · refine Or.inr ⟨?_, h⟩
        by_contra hn
        exact hν (by simp [term, p, E.rayPolynomial_eq_zero_of_notMem_exponents hn])
    have hsplit := Summable.tsum_union_disjoint (f := fun ν => term ν t) hdis
      (hs.summable.subtype _) (hs.summable.subtype _)
    have hsplitRest := Summable.tsum_union_disjoint (f := fun ν => term ν t) hdisRest
      (hs.summable.subtype _) (hs.summable.subtype _)
    calc
      _ = ∑' ν : ↥((B ∪ C) ∪ rest), term ν.val t :=
        ((tsum_subtype_eq_of_support_subset hsupport).trans hs.tsum_eq).symm
      _ = _ := by rw [hsplitRest, hsplit, tsum_fintype, tsum_fintype]
  have hp (ν : B) : (p ν.val).natDegree ≤ d := by
    by_cases h : ν.val ∈ E.exponents
    · exact hd ν.val ⟨h, hre ν.val ν.property⟩
    · simpa only [p, E.rayPolynomial_eq_zero_of_notMem_exponents h, natDegree_zero] using Nat.zero_le d
  let η (ν : P.ComplexDual) (t : ℝ) := (p ν).eval (t : ℂ) / (t : ℂ) ^ d
  let ε (t : ℝ) := normalizedFaceValue f a H t / (t : ℂ) ^ d -
    ∑ ν : B, (p ν.val).coeff d * phase ν.val t
  have hBlim : Tendsto (fun t : ℝ =>
      ∑ ν : B, (η ν.val t - (p ν.val).coeff d) * phase ν.val t) atTop (𝓝 0) := by
    have h (ν : B) : Tendsto (fun t : ℝ =>
        (η ν.val t - (p ν.val).coeff d) * phase ν.val t) atTop (𝓝 0) := by
      apply tendsto_phase_mul_zero ?_ (hre ν.val ν.property)
      have hc : Tendsto (fun _ : ℝ => (p ν.val).coeff d) atTop (𝓝 ((p ν.val).coeff d)) :=
        tendsto_const_nhds
      simpa only [η, sub_self] using (tendsto_eval_div_pow (p ν.val) (hp ν)).sub hc
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset B) (fun ν _ => h ν)
  have hClim : Tendsto (fun t : ℝ => ∑ ν : C, η ν.val t * phase ν.val t) atTop (𝓝 0) := by
    have h (ν : C) : Tendsto (fun t : ℝ => η ν.val t * phase ν.val t) atTop (𝓝 0) := by
      apply tendsto_phase_mul_zero ?_ ν.property.1.2
      have hz : (p ν.val).coeff d = 0 := hsupp ν.val ν.property.1 ν.property.2
      simpa only [η, hz] using tendsto_eval_div_pow (p ν.val) (hd ν.val ν.property.1)
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset C) (fun ν _ => h ν)
  have hRes : Tendsto (fun t : ℝ => residual t / (t : ℂ) ^ d) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (t : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_inv_atTop_zero
    simpa only [div_eq_mul_inv, inv_pow, zero_mul] using hresidual.mul (hinv.pow d)
  have hε : Tendsto ε atTop (𝓝 0) := by
    refine (by simpa only [add_zero] using (hBlim.add hClim).add hRes :
      Tendsto (fun t : ℝ =>
        (∑ ν : B, (η ν.val t - (p ν.val).coeff d) * phase ν.val t) +
          (∑ ν : C, η ν.val t * phase ν.val t) + residual t / (t : ℂ) ^ d) atTop (𝓝 0)).congr' ?_
    filter_upwards [hseries] with t ht
    simp only [ε, ht, add_div, Finset.sum_div, term, η, sub_mul, Finset.sum_sub_distrib,
      mul_div_right_comm]
    ring
  have h := hsample 0 (fun ν => Polynomial.C ((p ν.val).coeff d))
    (fun t => normalizedFaceValue f a H t / (t : ℂ) ^ d) ε
    (fun ν => by rw [natDegree_C]) hε (Eventually.of_forall fun t => by
      simp only [eval_C, ε, phase]
      abel)
  simpa only [pow_zero, div_one, coeff_C_zero, p] using h

end Langlands.RealReductive.CoefficientExpansion
