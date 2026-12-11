import Langlands.Representation.RealReductive.FaceRayDirection

/-! # A nonzero leading coefficient on a separating face ray -/

open Polynomial

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {X : Type x}

variable (E : CoefficientExpansion P X)

private theorem natDegree_rayPolynomial_le_totalDegree (ν : P.ComplexDual)
    (a : X) (H : P.splitPart) :
    (E.rayPolynomial ν a H).natDegree ≤ (E.polynomial ν a).totalDegree := by
  unfold rayPolynomial
  refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  exact (natDegree_C_mul_X_pow_le _ _).trans (MvPolynomial.le_totalDegree hm)

/-- If the active exponents have nonpositive real parts on the chamber and the neutral
set is nonempty, there is an interior ray that separates the neutral exponents. On this
ray some neutral coefficient attains the largest neutral degree over all arguments. -/
def FaceRayLeadingCoefficientStatement : Prop :=
  E.HasFiniteLeadingExponents →
    (∀ ν ∈ E.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0) →
    (E.neutralExponents P.regularElement).Nonempty →
    ∃ H ∈ P.openPositiveChamber, (E.neutralExponents H).Finite ∧
      Set.InjOn (fun ν : P.ComplexDual => ν H) (E.neutralExponents H) ∧
      ∃ (μ : E.neutralExponents H) (d : ℕ) (a : X),
        (E.rayPolynomial μ.val a H).coeff d ≠ 0 ∧
        ∀ ν ∈ E.neutralExponents H, ∀ b : X, (E.rayPolynomial ν b H).natDegree ≤ d

theorem exists_faceRayLeadingCoefficient : E.FaceRayLeadingCoefficientStatement := by
  classical
  intro hfin hle hne
  have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hα => hα.2
  let B := E.neutralExponents P.regularElement
  have hB : B.Finite :=
    (E.finite_neutralExponents_and_realPart_gap hfin hreg
      (fun ν hν => hle ν hν.1 _ hreg)).1
  let degrees := (Finset.range (E.degreeBound + 1)).filter fun n =>
    ∃ ν ∈ B, ∃ a : X, E.polynomial ν a ≠ 0 ∧ (E.polynomial ν a).totalDegree = n
  have hmem {ν : P.ComplexDual} (hν : ν ∈ B) {a : X} (hp : E.polynomial ν a ≠ 0) :
      (E.polynomial ν a).totalDegree ∈ degrees :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (E.totalDegree_le ν a)),
        ν, hν, a, hp, rfl⟩
  obtain ⟨ν₀, hν₀⟩ := hne
  obtain ⟨a₀, H₀, hcoeff₀⟩ := hν₀.1
  have hp₀ : E.polynomial ν₀ a₀ ≠ 0 := by
    intro hp
    simp [coefficient, hp] at hcoeff₀
  have hdegrees : degrees.Nonempty := ⟨_, hmem hν₀ hp₀⟩
  let d := degrees.max' hdegrees
  obtain ⟨μ, hμ, a, hp, hd⟩ := (Finset.mem_filter.mp (degrees.max'_mem hdegrees)).2
  let p := E.polynomial μ a
  change p ≠ 0 at hp
  change p.totalDegree = d at hd
  obtain ⟨m, hm, hmdeg⟩ := p.support.exists_mem_eq_sup
    (MvPolynomial.support_nonempty.mpr hp) (fun m => m.sum fun _ n => n)
  have hmdeg' : m.degree = d := hmdeg.symm.trans hd
  have htop : MvPolynomial.homogeneousComponent d p ≠ 0 := by
    intro hz
    have hc := congrArg (fun q : MvPolynomial _ ℂ => q.coeff m) hz
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left hmdeg',
      AddMonoidAlgebra.coeff_zero] at hc
    change p.coeff m = 0 at hc
    exact MvPolynomial.mem_support_iff.mp hm hc
  obtain ⟨H, hH, hsep, hcoeff⟩ := exists_genericFaceRayDirection E hB μ a d htop
  have heq : E.neutralExponents H = B := E.neutralExponents_eq_of_nonpos hle hH hreg
  refine ⟨H, hH, heq ▸ hB, heq ▸ hsep, ⟨μ, heq ▸ hμ⟩, d, a, hcoeff, ?_⟩
  intro ν hν b
  apply (E.natDegree_rayPolynomial_le_totalDegree ν b H).trans
  by_cases hz : E.polynomial ν b = 0
  · simp [hz]
  · exact degrees.le_max' _ (hmem (heq ▸ hν) hz)

end Langlands.RealReductive.CoefficientExpansion
