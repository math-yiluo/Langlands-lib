import Langlands.Analysis.PointwiseDerivativeLimitOn
import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.RegroupedFaceSplitDerivative

/-! # Derivative limits for the finite samples of a face ray -/

noncomputable section

open Filter Polynomial
open scoped BigOperators ContDiff Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

private theorem affineRayPolynomial_zero_left {A : Type x}
    (E : CoefficientExpansion P A) (ν : P.ComplexDual) (a : A) (H : P.splitPart) :
    E.affineRayPolynomial ν a 0 H = E.rayPolynomial ν a H := by
  apply sub_eq_zero.mp
  have hrange := Set.infinite_range_of_injective Complex.ofReal_injective
  refine Polynomial.eq_zero_of_infinite_isRoot _ (hrange.mono ?_)
  rintro _ ⟨t, rfl⟩
  change ((E.affineRayPolynomial ν a 0 H) - E.rayPolynomial ν a H).eval (t : ℂ) = 0
  simp only [eval_sub, E.eval_affineRayPolynomial, E.eval_rayPolynomial, zero_add, sub_self]

/-- For two regrouped expansions related by a derivative on a complementary split line,
a degree bound on the neutral ray polynomials of the original function also bounds
those of its derivative. Their coefficients at this degree satisfy the same derivative
relation. -/
def FaceRaySplitDerivativeLimitStatement : Prop :=
  ∀ (h : P₀.StandardFace P)
    (E₀ : Bool → CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
    (E : Bool → CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    (f : Bool → G → ℂ),
    (∀ i, (E₀ i).IsChamberExpansion (f i) ∧ (E₀ i).HasFiniteLeadingExponents ∧
      (E i).IsRegrouping h (E₀ i) ∧ (E i).IsFaceExpansion (f i) ∧ (E i).HasFiniteLeadingExponents) →
    ∀ (H : P.splitPart) (T Y : P₀.splitPart),
      H ∈ P.openPositiveChamber → P₀.rho (h.inclusion H) = P.rho H →
      ∀ (k₁ k₂ : R.maximalCompact) (m : ℝ → P.zeroLeviSubgroup) (s : Set ℝ), IsOpen s →
        (∀ t ∈ s, P.splitProj ((T + t • Y : P₀.splitPart) : 𝔸) = 0 ∧
          (m t : G) = (P₀.splitPartExp (T + t • Y) : G) ∧
          (∀ᶠ r : ℝ in atTop, h.inclusion (r • H) + (T + t • Y) ∈ P₀.openPositiveChamber)) →
        let a (t : ℝ) := (k₁, m t, k₂)
        (∀ r : ℝ, ContinuousOn (fun t => normalizedFaceValue (f true) (a t) H r) s) →
        (∀ (r : ℝ) (t : ℝ), t ∈ s →
          HasDerivAt (fun z => normalizedFaceValue (f false) (a z) H r)
            (normalizedFaceValue (f true) (a t) H r) t) →
        ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
          Set.InjOn (fun ν : P.ComplexDual => ν H) B →
          (∀ i μ, μ ∈ (E i).leadingExponents → (μ H).re ≤ 0) →
          (∀ i, (E i).neutralExponents H ⊆ B) →
          ∀ (d : ℕ),
            (∀ t ∈ s, ∀ ν ∈ (E false).neutralExponents H,
              ((E false).rayPolynomial ν (a t) H).natDegree ≤ d) →
            (∀ t ∈ s, ∀ ν ∈ (E true).neutralExponents H,
              ((E true).rayPolynomial ν (a t) H).natDegree ≤ d) ∧
              ∀ (j : B) (t : ℝ), t ∈ s →
                HasDerivAt (fun z => ((E false).rayPolynomial j.val (a z) H).coeff d)
                  (((E true).rayPolynomial j.val (a t) H).coeff d) t

theorem faceRaySplitDerivativeLimit :
    FaceRaySplitDerivativeLimitStatement (P₀ := P₀) (P := P) := by
  intro h E₀ E f hexp H T Y hH hρ k₁ k₂ m s hs hline a hf' hdiff B hB hre hsep hle hsub d hd
  let Bounded (i : Bool) (D : ℕ) :=
    ∀ x ∈ s, ∀ ν ∈ (E i).neutralExponents H, ((E i).rayPolynomial ν (a x) H).natDegree ≤ D
  have compare (D : ℕ) (hD₀ : Bounded false D) (hD₁ : Bounded true D)
      (j : B) (t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun z => ((E false).rayPolynomial j.val (a z) H).coeff D)
        (((E true).rayPolynomial j.val (a t) H).coeff D) t := by
    obtain ⟨S, w, hsample⟩ := exists_normalizedFaceRay_samples hH hB hre hsep j
    let c (i : Bool) (x : ℝ) := ((E i).rayPolynomial j.val (a x) H).coeff D
    let F (i : Bool) (n : ℕ) (x : ℝ) :=
      Complex.exp (-j.val H * (n : ℂ)) *
        ∑ u : S, w u * (normalizedFaceValue (f i) (a x) H ((n : ℝ) + u.val) /
          (↑((n : ℝ) + u.val) : ℂ) ^ D)
    have hC (i : Bool) : ContDiffOn ℝ ∞ (c i) s := by
      obtain ⟨hch, hfin, hreg, _, _⟩ := hexp i
      have := (regroupedFaceSplitDerivative h (E₀ i) (E i) (f i) hch hfin hreg H T Y hρ
        k₁ k₂ m s hs hline j.val D).1
      simpa only [c, a, affineRayPolynomial_zero_left] using this
    have hder (n : ℕ) (x : ℝ) (hx : x ∈ s) : HasDerivAt (F false n) (F true n x) x := by
      apply HasDerivAt.const_mul
      apply HasDerivAt.fun_sum
      intro u _
      exact ((hdiff ((n : ℝ) + u.val) x hx).div_const _).const_mul _
    have hCF' (n : ℕ) : ContinuousOn (F true n) s := by
      apply ContinuousOn.const_mul
      exact continuousOn_finsetSum _ fun u _ => ((hf' ((n : ℝ) + u.val)).div_const _).const_mul _
    have hCF (n : ℕ) : ContDiffOn ℝ 1 (F false n) s := by
      rw [contDiffOn_one_iff_derivWithin hs.uniqueDiffOn]
      refine ⟨fun x hx => (hder n x hx).differentiableAt.differentiableWithinAt,
        (hCF' n).congr ?_⟩
      intro x hx
      rw [derivWithin_of_isOpen hs hx, (hder n x hx).deriv]
    have hlim (i : Bool) (hi : Bounded i D) (x : ℝ) (hx : x ∈ s) :
        Tendsto (fun n : ℕ => F i n x) atTop (𝓝 (c i x)) := by
      obtain ⟨_, _, _, hface, hfin⟩ := hexp i
      have h := hsample hface hfin (hle i) (hsub i) (a x) D (hi x hx)
      simpa only [Function.comp_def, F, c, Complex.ofReal_natCast] using
        h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact Langlands.Analysis.pointwiseDerivativeLimitOn s hs (F false) (c false) (c true)
      hCF ((hC false).of_le (by simp)) (hC true).continuousOn (hlim false hD₀)
      (fun x hx => by simpa only [(hder _ x hx).deriv] using hlim true hD₁ x hx) t ht
  have lower (D : ℕ) (hD : d ≤ D) : Bounded true D → Bounded true d := by
    induction D, hD using Nat.le_induction with
    | base => exact id
    | succ N hN ih =>
      intro hbound
      apply ih
      intro x hx ν hν
      let j : B := ⟨ν, hsub true hν⟩
      have htop : ((E true).rayPolynomial ν (a x) H).coeff (N + 1) = 0 := by
        have hder := compare (N + 1)
          (fun y hy μ hμ => (hd y hy μ hμ).trans (hN.trans (Nat.le_succ N))) hbound j x hx
        have hzero : (fun y => ((E false).rayPolynomial ν (a y) H).coeff (N + 1))
            =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [hs.mem_nhds hx] with y hy
          by_cases hμ : ν ∈ (E false).exponents
          · exact coeff_eq_zero_of_natDegree_lt
              ((hd y hy ν ⟨hμ, hre ν j.property⟩).trans_lt (Nat.lt_succ_of_le hN))
          · rw [(E false).rayPolynomial_eq_zero_of_notMem_exponents hμ (a y) H, coeff_zero]
        exact hder.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hzero)
      refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
      rcases eq_or_lt_of_le (Nat.succ_le_iff.mpr hk) with heq | hlt
      · exact heq ▸ htop
      · exact coeff_eq_zero_of_natDegree_lt ((hbound x hx ν hν).trans_lt hlt)
  have hbounded : Bounded true d :=
    lower (max d (E true).degreeBound) (le_max_left _ _)
      (fun x _ ν _ => ((E true).natDegree_rayPolynomial_le ν (a x) H).trans (le_max_right _ _))
  exact ⟨hbounded, compare d hd hbounded⟩

end Langlands.RealReductive.CoefficientExpansion
