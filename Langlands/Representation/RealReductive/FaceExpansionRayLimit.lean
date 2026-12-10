import Langlands.Analysis.FaceExponentialPolynomialTail
import Langlands.Analysis.FaceRayCoefficientExtraction
import Langlands.Representation.RealReductive.CoefficientAsymptoticsStatement
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Extraction from a normalized coefficient expansion on a face -/

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

namespace CoefficientExpansion

variable {X : Type x} (E : CoefficientExpansion P X)

/-- The univariate polynomial obtained by restricting a coefficient to the ray `t • H`. -/
def rayPolynomial (ν : P.ComplexDual) (a : X) (H : P.splitPart) : ℂ[X] :=
  let p := E.polynomial ν a
  let w (i : Fin (Module.finrank ℝ P.splitPart)) : ℂ := (Module.finBasis ℝ P.splitPart).repr H i
  ∑ m ∈ p.support, C (p.coeff m * ∏ i ∈ m.support, w i ^ m i) *
    Polynomial.X ^ (m.sum fun _ n => n)

theorem natDegree_rayPolynomial_le (ν : P.ComplexDual) (a : X) (H : P.splitPart) :
    (E.rayPolynomial ν a H).natDegree ≤ E.degreeBound := by
  unfold rayPolynomial
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans
    ((MvPolynomial.le_totalDegree hm).trans (E.totalDegree_le ν a))

theorem eval_rayPolynomial (ν : P.ComplexDual) (a : X) (H : P.splitPart) (t : ℝ) :
    (E.rayPolynomial ν a H).eval (t : ℂ) = E.coefficient ν a (t • H) := by
  unfold rayPolynomial coefficient
  rw [MvPolynomial.eval_eq, eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, Complex.ofReal_mul, eval_mul, eval_C,
    eval_pow, eval_X, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.sum]
  ring

theorem rayPolynomial_eq_zero_of_notMem_exponents {ν : P.ComplexDual}
    (hν : ν ∉ E.exponents) (a : X) (H : P.splitPart) :
    E.rayPolynomial ν a H = 0 := by
  have hrange := Set.infinite_range_of_injective Complex.ofReal_injective
  refine Polynomial.eq_zero_of_infinite_isRoot _ (hrange.mono ?_)
  rintro _ ⟨t, rfl⟩
  change (E.rayPolynomial ν a H).eval (t : ℂ) = 0
  rw [E.eval_rayPolynomial]
  by_contra hn
  exact hν ⟨a, t • H, hn⟩

/-- Active exponents whose real part vanishes when evaluated on a chosen ray. -/
def neutralExponents (H : P.splitPart) : Set P.ComplexDual :=
  {ν ∈ E.exponents | (ν H).re = 0}

set_option maxHeartbeats 600000 in
/-- On an interior ray the real-part-zero exponents are finite, and every remaining
active exponent is separated from zero by a common negative margin. -/
theorem finite_neutralExponents_and_realPart_gap (hfin : E.HasFiniteLeadingExponents)
    {H : P.splitPart} (hH : H ∈ P.openPositiveChamber)
    (hle : ∀ μ ∈ E.leadingExponents, (μ H).re ≤ 0) :
    (E.neutralExponents H).Finite ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ ν ∈ E.exponents, ν ∈ E.neutralExponents H ∨ (ν H).re ≤ -δ := by
  classical
  let A := P.positiveRoots_finite.toFinset.image fun α => α H
  let B := (hfin.1.toFinset.filter fun μ => (μ H).re < 0).image fun μ => -(μ H).re
  let S := insert 1 (A ∪ B)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := S.min' hS
  have hδ : 0 < δ := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hr
      exact hH α (P.positiveRoots_finite.mem_toFinset.mp hα)
    · obtain ⟨μ, hμ, rfl⟩ := Finset.mem_image.mp hr
      exact neg_pos.mpr (Finset.mem_filter.mp hμ).2
  have hroot (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots) : δ ≤ α H := by
    have hmem : α H ∈ A :=
      Finset.mem_image_of_mem _ (P.positiveRoots_finite.mem_toFinset.mpr hα)
    exact Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_left B hmem))
  have hlead (μ : P.ComplexDual) (hμ : μ ∈ E.leadingExponents) (hneg : (μ H).re < 0) :
      δ ≤ -(μ H).re := by
    have hmem : -(μ H).re ∈ B :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hfin.1.mem_toFinset.mpr hμ, hneg⟩)
    exact Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_right A hmem))
  have hshift (η : Module.Dual ℝ P.splitPart) (hη : η ∈ AddSubmonoid.closure P.positiveRoots) :
      η = 0 ∨ δ ≤ η H := by
    induction hη using AddSubmonoid.closure_induction with
    | mem α hα => exact Or.inr (hroot α hα)
    | zero => exact Or.inl rfl
    | add α β _ _ ha hb =>
      rcases ha with rfl | ha
      · simpa using hb
      rcases hb with rfl | hb
      · simpa using (Or.inr ha : α = 0 ∨ δ ≤ α H)
      exact Or.inr (by change δ ≤ α H + β H; linarith)
  have hcases (ν : P.ComplexDual) (hν : ν ∈ E.exponents) :
      (ν ∈ E.neutralExponents H ∧ ν ∈ E.leadingExponents) ∨ (ν H).re ≤ -δ := by
    obtain ⟨μ, hμ, η, hη, rfl⟩ := hfin.2 ν hν
    rcases hshift η hη with rfl | hηH
    · have hzero : ParabolicPair.ComplexDual.ofReal (P := P) 0 = 0 := by rfl
      rw [hzero, sub_zero]
      rcases lt_or_eq_of_le (hle μ hμ) with hneg | heq
      · exact Or.inr (by linarith [hlead μ hμ hneg])
      · exact Or.inl ⟨⟨hμ.1, heq⟩, hμ⟩
    · right
      change (μ H - (η H : ℂ)).re ≤ -δ
      rw [Complex.sub_re, Complex.ofReal_re]
      linarith [hle μ hμ]
  refine ⟨hfin.1.subset ?_, δ, hδ, fun ν hν => (hcases ν hν).imp And.left id⟩
  intro ν hν
  rcases hcases ν hν.1 with h | h
  · exact h.2
  · have heq : (ν H).re = 0 := hν.2
    linarith

/-- The value of the face slice with its half-sum of roots removed from the exponent. -/
def normalizedFaceValue (f : G → ℂ)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (H : P.splitPart)
    (t : ℝ) : ℂ :=
  Complex.exp (↑(P.rho H * t) : ℂ) *
    f ((a.1 : G) * (P.splitPartExp (t • H) : G) * (a.2.1 : G) * (a.2.2 : G))

variable {F : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)}

private theorem eventually_rayExpansion {f : G → ℂ} (hF : F.IsFaceExpansion f)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)
    {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) :
    ∀ᶠ t : ℝ in atTop,
      (Summable fun ν => ‖(F.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ))‖) ∧
      HasSum (fun ν => (F.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ)))
        (normalizedFaceValue f a H t) := by
  obtain ⟨r, _, hr⟩ := hF a.1 a.2.1 a.2.2
  have hray : ∀ᶠ t : ℝ in atTop, ∀ α ∈ P.positiveRoots, r < α (t • H) :=
    P.positiveRoots_finite.eventually_all.mpr fun α hα =>
      (eventually_gt_atTop (r / α H)).mono fun t ht => by
        simpa only [map_smul, smul_eq_mul] using (div_lt_iff₀ (hH α hα)).mp ht
  filter_upwards [hray] with t ht
  obtain ⟨habs, hsum⟩ := hr (t • H) ht
  have hterm (ν : P.ComplexDual) :
      Complex.exp (↑(P.rho H * t) : ℂ) * F.term ν a (t • H) =
        (F.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ)) := by
    rw [term, eval_rayPolynomial, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [map_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
    ring
  constructor
  · simp_rw [← hterm, norm_mul]
    exact habs.mul_left _
  · simp_rw [← hterm, normalizedFaceValue]
    exact hsum.mul_left _

/-- Fixed finite shifts recover the degree-`d` term of a chosen exponent from any
expansion whose real-part-zero exponents belong to the same finite set. The degree
bound `d` is required only for the real-part-zero polynomials in that expansion. -/
def NormalizedFaceRaySamplesStatement : Prop :=
  ∀ {H : P.splitPart}, H ∈ P.openPositiveChamber →
    ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
    Set.InjOn (fun ν : P.ComplexDual => ν H) B → ∀ j : B,
    ∃ (S : Finset ℝ) (w : S → ℂ),
      ∀ {F : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)}
      {f : G → ℂ}, F.IsFaceExpansion f → F.HasFiniteLeadingExponents →
      (∀ μ ∈ F.leadingExponents, (μ H).re ≤ 0) → F.neutralExponents H ⊆ B →
      ∀ (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (d : ℕ),
        (∀ ν ∈ F.neutralExponents H, (F.rayPolynomial ν a H).natDegree ≤ d) →
        Tendsto (fun t : ℝ => Complex.exp (-j.val H * (t : ℂ)) *
          ∑ u : S, w u * (normalizedFaceValue f a H (t + u.val) / (↑(t + u.val) : ℂ) ^ d))
          atTop (𝓝 ((F.rayPolynomial j.val a H).coeff d))

set_option maxHeartbeats 900000 in
theorem exists_normalizedFaceRay_samples : NormalizedFaceRaySamplesStatement (P := P) := by
  classical
  intro H hH B hB hre hsep j
  let _ := hB.fintype
  obtain ⟨S, w, hw⟩ := Langlands.Analysis.faceRayCoefficientExtraction
    (fun ν : B => ν.val H)
    (fun ν μ he => Subtype.ext (hsep ν.property μ.property he)) (fun ν => hre ν.val ν.property) j
  refine ⟨S, w, ?_⟩
  intro F f hF hfin hle hsubset a d hd
  obtain ⟨_, δ, hδ, hgap⟩ := F.finite_neutralExponents_and_realPart_gap hfin hH hle
  let rest : Set P.ComplexDual := {ν ∈ F.exponents | ν ∉ B}
  have hdis : Disjoint B rest := Set.disjoint_left.mpr fun _ h hrest => hrest.2 h
  let term (ν : P.ComplexDual) (t : ℝ) :=
    (F.rayPolynomial ν a H).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ))
  let residual (t : ℝ) := ∑' ν : rest, term ν t
  obtain ⟨T, hT⟩ := eventually_atTop.mp (eventually_rayExpansion hF a hH)
  have hresidual : Tendsto residual atTop (𝓝 0) := by
    refine Langlands.Analysis.tendsto_tsum_exponentialPolynomialTail
      (fun ν : rest => F.rayPolynomial ν.val a H) (fun ν => ν.val H) F.degreeBound T hδ
      (fun ν => F.natDegree_rayPolynomial_le ν.val a H)
      (fun ν => (hgap ν.val ν.property.1).resolve_left (fun hn => ν.property.2 (hsubset hn))) ?_
    intro k
    exact (hT (T + (k.val : ℝ)) (by simp)).1.subtype rest
  have hdegrees (ν : B) : (F.rayPolynomial ν.val a H).natDegree ≤ d := by
    by_cases hν : ν.val ∈ F.exponents
    · exact hd ν.val ⟨hν, hre ν.val ν.property⟩
    · simp [F.rayPolynomial_eq_zero_of_notMem_exponents hν]
  refine hw d (fun ν => F.rayPolynomial ν.val a H) (normalizedFaceValue f a H) residual
    hdegrees hresidual ?_
  filter_upwards [eventually_ge_atTop T] with t ht
  have hs : HasSum (fun ν => term ν t) (normalizedFaceValue f a H t) := (hT t ht).2
  have hsupport : Function.support (fun ν => term ν t) ⊆ B ∪ rest := by
    intro ν hν
    by_cases hmem : ν ∈ B
    · exact Or.inl hmem
    · refine Or.inr ⟨?_, hmem⟩
      by_contra hn
      exact hν (by simp [term, F.rayPolynomial_eq_zero_of_notMem_exponents hn])
  have hsplit := Summable.tsum_union_disjoint (f := fun ν => term ν t) hdis
    (hs.summable.subtype _) (hs.summable.subtype _)
  calc
    normalizedFaceValue f a H t = ∑' ν : ↥(B ∪ rest), term ν t :=
      ((tsum_subtype_eq_of_support_subset hsupport).trans hs.tsum_eq).symm
    _ = _ := by rw [hsplit, tsum_fintype]

end CoefficientExpansion

end Langlands.RealReductive
