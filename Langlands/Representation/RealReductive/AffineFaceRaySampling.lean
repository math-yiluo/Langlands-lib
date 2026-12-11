import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.RegroupedFaceRayCoefficients

/-! # Normalized face extraction on an affine face ray -/

set_option autoImplicit false

noncomputable section

open Filter Polynomial
open scoped Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- Normalize only the parameter increasing along the ray, keeping the
affine offset in the coefficient. -/
def normalizedAffineFaceValue (f : G → ℂ)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (T H : P.splitPart) (t : ℝ) : ℂ :=
  Complex.exp (↑(P.rho H * t) : ℂ) *
    f ((a.1 : G) * (P.splitPartExp (T + t • H) : G) * (a.2.1 : G) * (a.2.2 : G))

theorem normalizedAffineFaceValue_zero (f : G → ℂ)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (H : P.splitPart) (t : ℝ) :
    normalizedAffineFaceValue f a 0 H t = normalizedFaceValue f a H t := by
  simp only [normalizedAffineFaceValue, zero_add, normalizedFaceValue]

private theorem affineRayPolynomial_eq_zero_of_notMem
    (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
    {ν : P.ComplexDual} (hν : ν ∉ E.exponents)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (T H : P.splitPart) :
    E.affineRayPolynomial ν a T H = 0 := by
  refine Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective
    Complex.ofReal_injective).mono ?_)
  rintro _ ⟨t, rfl⟩
  change (E.affineRayPolynomial ν a T H).eval (t : ℂ) = 0
  rw [E.eval_affineRayPolynomial]
  by_contra hn
  exact hν ⟨a, T + t • H, hn⟩

/-- The finite shifts for an imaginary frequency also work on affine rays with
the same direction. The offset contributes an exponential factor and translates
the base of the ray polynomial. -/
def AffineFaceRaySamplingStatement : Prop :=
  ∀ (H : P.splitPart), H ∈ P.openPositiveChamber →
    ∀ {B : Set P.ComplexDual}, B.Finite → (∀ ν ∈ B, (ν H).re = 0) →
      Set.InjOn (fun ν : P.ComplexDual => ν H) B →
      ∀ μ : B, ∃ (S : Finset ℝ) (weight : S → ℂ),
        ∀ (E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact))
          (f : G → ℂ), E.IsFaceExpansion f → E.HasFiniteLeadingExponents →
          (∀ ν ∈ E.leadingExponents, (ν H).re ≤ 0) → E.neutralExponents H ⊆ B →
          ∀ (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) (T : P.splitPart) (d : ℕ),
            (∀ ν ∈ E.neutralExponents H, (E.affineRayPolynomial ν a T H).natDegree ≤ d) →
            Tendsto (fun t : ℝ => Complex.exp (-μ.val H * (t : ℂ)) *
              ∑ j : S, weight j *
                (normalizedAffineFaceValue f a T H (t + j.val) / (↑(t + j.val) : ℂ) ^ d))
                atTop (𝓝 (Complex.exp (μ.val T - (P.rho T : ℂ)) *
                  (E.affineRayPolynomial μ.val a T H).coeff d))

set_option maxHeartbeats 600000 in
theorem affineFaceRaySampling : AffineFaceRaySamplingStatement (P := P) := by
  classical
  intro H hH B hB hre hsep μ
  let _ := hB.fintype
  obtain ⟨S, weight, hsample⟩ := Langlands.Analysis.faceRayCoefficientExtraction
    (fun ν : B => ν.val H) (fun ν η he => Subtype.ext (hsep ν.property η.property he))
    (fun ν => hre ν.val ν.property) μ
  refine ⟨S, weight, ?_⟩
  intro E f hE hfin hle hsub a T d hd
  obtain ⟨_, δ, hδ, hgap⟩ := E.finite_neutralExponents_and_realPart_gap hfin hH hle
  let rest : Set P.ComplexDual := {ν ∈ E.exponents | ν ∉ B}
  have hdis : Disjoint B rest := Set.disjoint_left.mpr fun _ h hrest => hrest.2 h
  let q (ν : P.ComplexDual) :=
    C (Complex.exp (ν T - (P.rho T : ℂ))) * E.affineRayPolynomial ν a T H
  let term (ν : P.ComplexDual) (t : ℝ) := (q ν).eval (t : ℂ) * Complex.exp (ν H * (t : ℂ))
  let residual (t : ℝ) := ∑' ν : rest, term ν.val t
  have hdeg (ν : P.ComplexDual) : (q ν).natDegree ≤ E.degreeBound :=
    (natDegree_C_mul_le _ _).trans (E.natDegree_affineRayPolynomial_le ν a T H)
  obtain ⟨r, _, hr⟩ := hE a.1 a.2.1 a.2.2
  have hray : ∀ᶠ t : ℝ in atTop, ∀ α ∈ P.positiveRoots, r < α (T + t • H) :=
    P.positiveRoots_finite.eventually_all.mpr fun α hα =>
      (eventually_gt_atTop ((r - α T) / α H)).mono fun t ht => by
        have hprod := (div_lt_iff₀ (hH α hα)).mp ht
        rw [map_add, map_smul, smul_eq_mul]
        linarith
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp hray
  have hseries (t : ℝ) (ht : t₀ ≤ t) :
      (Summable fun ν => ‖term ν t‖) ∧ HasSum (fun ν => term ν t) (normalizedAffineFaceValue f a T H t) := by
    obtain ⟨ha, hs⟩ := hr (T + t • H) (ht₀ t ht)
    have he (ν : P.ComplexDual) :
        Complex.exp (↑(P.rho H * t) : ℂ) * E.term ν a (T + t • H) = term ν t := by
      dsimp only [term, q]
      rw [CoefficientExpansion.term, eval_mul, eval_C, E.eval_affineRayPolynomial]
      rw [mul_left_comm, ← Complex.exp_add,
        mul_comm (Complex.exp (ν T - (P.rho T : ℂ))) (E.coefficient ν a (T + t • H)),
        mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [map_add, map_smul, Complex.real_smul, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    constructor
    · simp_rw [← he, norm_mul]
      exact ha.mul_left _
    · simp_rw [← he, normalizedAffineFaceValue]
      exact hs.mul_left _
  have hresidual : Tendsto residual atTop (𝓝 0) :=
    Langlands.Analysis.tendsto_tsum_exponentialPolynomialTail
      (fun ν : rest => q ν.val) (fun ν => ν.val H) E.degreeBound t₀ hδ
      (fun ν => hdeg ν.val)
      (fun ν => (hgap ν.val ν.property.1).resolve_left (fun hn => ν.property.2 (hsub hn)))
      (fun j => (hseries (t₀ + (j.val : ℝ)) (by simp)).1.subtype rest)
  have hdegrees (ν : B) : (q ν.val).natDegree ≤ d := by
    by_cases hν : ν.val ∈ E.exponents
    · exact (natDegree_C_mul_le _ _).trans (hd ν.val ⟨hν, hre ν.val ν.property⟩)
    · simp [q, affineRayPolynomial_eq_zero_of_notMem E hν]
  rw [← coeff_C_mul]
  refine hsample d (fun ν => q ν.val) (normalizedAffineFaceValue f a T H) residual hdegrees
    hresidual ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  have hs := (hseries t ht).2
  have hsupport : Function.support (fun ν => term ν t) ⊆ B ∪ rest := by
    intro ν hν
    by_cases hBν : ν ∈ B
    · exact Or.inl hBν
    · refine Or.inr ⟨?_, hBν⟩
      by_contra hn
      exact hν (by simp [term, q, affineRayPolynomial_eq_zero_of_notMem E hn])
  have hsplit := Summable.tsum_union_disjoint (f := fun ν => term ν t) hdis
    (hs.summable.subtype _) (hs.summable.subtype _)
  calc
    _ = ∑' ν : ↥(B ∪ rest), term ν.val t :=
      ((tsum_subtype_eq_of_support_subset hsupport).trans hs.tsum_eq).symm
    _ = _ := by rw [hsplit, tsum_fintype]

end Langlands.RealReductive.CoefficientExpansion
