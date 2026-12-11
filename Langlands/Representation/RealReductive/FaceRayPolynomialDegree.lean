import Langlands.Representation.RealReductive.FaceRayDirection

/-! # Detecting total degree on separated face rays -/

open Polynomial

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- Rays that separate a finite set of exponents detect the total degree
and the vanishing of every homogeneous component of a coefficient. -/
def FaceRayPolynomialDegreeStatement : Prop :=
  ∀ {X : Type x} (E : CoefficientExpansion P X) {B : Set P.ComplexDual}, B.Finite →
    ∀ (ν : P.ComplexDual) (a : X) (d : ℕ),
      (((E.polynomial ν a).totalDegree ≤ d) ↔
        ∀ H ∈ P.openPositiveChamber, Set.InjOn (fun μ : P.ComplexDual => μ H) B →
          (E.rayPolynomial ν a H).natDegree ≤ d) ∧
      ((MvPolynomial.homogeneousComponent d (E.polynomial ν a) = 0) ↔
        ∀ H ∈ P.openPositiveChamber, Set.InjOn (fun μ : P.ComplexDual => μ H) B →
          (E.rayPolynomial ν a H).coeff d = 0)

theorem faceRayPolynomialDegree : FaceRayPolynomialDegreeStatement (P := P) := by
  intro X E B hB ν a d
  have hCoeff (n : ℕ) :
      (MvPolynomial.homogeneousComponent n (E.polynomial ν a) = 0) ↔
        ∀ H ∈ P.openPositiveChamber, Set.InjOn (fun μ : P.ComplexDual => μ H) B →
          (E.rayPolynomial ν a H).coeff n = 0 := by
    constructor
    · intro h H _ _
      rw [E.coeff_rayPolynomial, h, map_zero]
    · intro hz
      by_contra hn
      obtain ⟨H, hH, hsep, hcoeff⟩ := exists_genericFaceRayDirection E hB ν a n hn
      exact hcoeff (hz H hH hsep)
  refine ⟨⟨?_, ?_⟩, hCoeff d⟩
  · intro hd H hH hsep
    exact natDegree_le_iff_coeff_eq_zero.mpr fun n hn =>
      (hCoeff n).mp (MvPolynomial.homogeneousComponent_eq_zero n _ (hd.trans_lt hn)) H hH hsep
  · intro h
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun m hm => ?_
    by_contra hn
    have hzero := (hCoeff m.degree).mpr fun H hH hsep =>
      coeff_eq_zero_of_natDegree_lt ((h H hH hsep).trans_lt (lt_of_not_ge hn))
    have hcoeff := congrArg (fun p : MvPolynomial _ ℂ => p.coeff m) hzero
    exact (MvPolynomial.mem_support_iff.mp hm) (by
      simpa [MvPolynomial.coeff_homogeneousComponent] using hcoeff)

/-- On the selected coefficient arguments, the neutral polynomials are
bounded by the given total degree, with the highest components supported
on the specified frequencies. -/
def HasNeutralPolynomialBound {X : Type x} (E : CoefficientExpansion P X)
    (arguments : Set X) (d : ℕ) (frequencies : Set P.ComplexDual) : Prop :=
  ∀ ν ∈ E.neutralExponents P.regularElement, ∀ a ∈ arguments,
    (E.polynomial ν a).totalDegree ≤ d ∧
      (ν ∉ frequencies → MvPolynomial.homogeneousComponent d (E.polynomial ν a) = 0)

theorem hasNeutralPolynomialBound_iff_separatedRays {X : Type x} (E : CoefficientExpansion P X)
    (hle : ∀ ν ∈ E.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0)
    (arguments : Set X) (d : ℕ) (frequencies : Set P.ComplexDual)
    {B : Set P.ComplexDual} (hB : B.Finite) :
    E.HasNeutralPolynomialBound arguments d frequencies ↔
      ∀ H ∈ P.openPositiveChamber, Set.InjOn (fun μ : P.ComplexDual => μ H) B →
        ∀ ν ∈ E.neutralExponents H, ∀ a ∈ arguments,
          (E.rayPolynomial ν a H).natDegree ≤ d ∧
            (ν ∉ frequencies → (E.rayPolynomial ν a H).coeff d = 0) := by
  have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hα => hα.2
  have hset (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) :
      E.neutralExponents H = E.neutralExponents P.regularElement :=
    E.neutralExponents_eq_of_nonpos hle hH hreg
  constructor
  · intro h H hH hsep ν hν a ha
    obtain ⟨hDegree, hSupport⟩ := h ν (hset H hH ▸ hν) a ha
    obtain ⟨hDegreeIff, hCoeffIff⟩ := faceRayPolynomialDegree E hB ν a d
    exact ⟨hDegreeIff.mp hDegree H hH hsep, fun hν' => hCoeffIff.mp (hSupport hν') H hH hsep⟩
  · intro h ν hν a ha
    obtain ⟨hDegreeIff, hCoeffIff⟩ := faceRayPolynomialDegree E hB ν a d
    exact ⟨hDegreeIff.mpr fun H hH hsep => (h H hH hsep ν ((hset H hH).symm ▸ hν) a ha).1,
      fun hν' => hCoeffIff.mpr fun H hH hsep => (h H hH hsep ν ((hset H hH).symm ▸ hν) a ha).2 hν'⟩

end Langlands.RealReductive.CoefficientExpansion
