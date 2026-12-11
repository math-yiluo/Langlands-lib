import Langlands.Representation.RealReductive.FaceRayLeadingCoefficient

/-! # A nonzero leading ray coefficient with prescribed finite spectral separation -/

set_option autoImplicit false

open Polynomial

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {X : Type x}

/-- The direction of a nonzero leading neutral ray coefficient can be chosen to
separate any prescribed finite superset of the neutral exponent set. -/
def FaceRayLeadingCoefficientSeparationStatement (E : CoefficientExpansion P X) : Prop :=
  E.HasFiniteLeadingExponents →
    (∀ ν ∈ E.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0) →
    (E.neutralExponents P.regularElement).Nonempty →
    ∀ {B : Set P.ComplexDual}, B.Finite → E.neutralExponents P.regularElement ⊆ B →
      ∃ H ∈ P.openPositiveChamber, Set.InjOn (fun ν : P.ComplexDual => ν H) B ∧
        ∃ (μ : B) (d : ℕ) (a : X), μ.val ∈ E.neutralExponents H ∧
          (E.rayPolynomial μ.val a H).coeff d ≠ 0 ∧
          ∀ ν ∈ E.neutralExponents H, ∀ b : X, (E.rayPolynomial ν b H).natDegree ≤ d

theorem exists_faceRayLeadingCoefficient_separating (E : CoefficientExpansion P X) :
    E.FaceRayLeadingCoefficientSeparationStatement := by
  classical
  intro hfin hle hne B hB hsub
  have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hα => hα.2
  let D := (Finset.range (E.degreeBound + 1)).filter fun n =>
    ∃ ν ∈ E.neutralExponents P.regularElement, ∃ a : X, ∃ H ∈ P.openPositiveChamber,
      (E.rayPolynomial ν a H).coeff n ≠ 0
  have hmem {ν : P.ComplexDual} (hν : ν ∈ E.neutralExponents P.regularElement)
      {a : X} {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) {n : ℕ}
      (hcoeff : (E.rayPolynomial ν a H).coeff n ≠ 0) : n ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((le_natDegree_of_ne_zero hcoeff).trans (E.natDegree_rayPolynomial_le ν a H))),
      ν, hν, a, H, hH, hcoeff⟩
  have hD : D.Nonempty := by
    obtain ⟨H, hH, _, _, ν, n, a, hcoeff, _⟩ := E.exists_faceRayLeadingCoefficient hfin hle hne
    have heq := E.neutralExponents_eq_of_nonpos hle hH hreg
    exact ⟨n, hmem (heq ▸ ν.property) hH hcoeff⟩
  let d := D.max' hD
  obtain ⟨μ, hμ, a, T, _, hc⟩ := (Finset.mem_filter.mp (D.max'_mem hD)).2
  have htop : MvPolynomial.homogeneousComponent d (E.polynomial μ a) ≠ 0 := by
    intro hz
    rw [E.coeff_rayPolynomial, hz, map_zero] at hc
    exact hc rfl
  obtain ⟨H, hH, hsep, hcoeff⟩ := exists_genericFaceRayDirection E hB μ a d htop
  have heq := E.neutralExponents_eq_of_nonpos hle hH hreg
  refine ⟨H, hH, hsep, ⟨μ, hsub hμ⟩, d, a, heq ▸ hμ, hcoeff, ?_⟩
  intro ν hν b
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  by_contra hc'
  exact (not_le_of_gt hn) (D.le_max' n (hmem (heq ▸ hν) hH hc'))

end Langlands.RealReductive.CoefficientExpansion
