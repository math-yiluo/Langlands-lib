import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleElementCentralizer
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableCoefficientRoot
import Mathlib.Topology.MetricSpace.Ultra.Pi

/-! # A polynomial selector for semisimple descent -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Module _root_.Polynomial Set
open ConjugationDomain
open Langlands.BaseChange (polynomialOfCoefficients polynomialOfCoefficients_isMonicOfDegree)

universe u v

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]

private theorem polynomialOfCoefficients_charpolyCoefficients (X : A) :
    polynomialOfCoefficients (charpolyCoefficients F X) = (Algebra.lmul F A X).charpoly := by
  conv_rhs => rw [(LinearMap.charpoly_monic (Algebra.lmul F A X)).as_sum,
    LinearMap.charpoly_natDegree]
  unfold polynomialOfCoefficients
  exact congrArg (Polynomial.X ^ finrank F A + ·)
    (Fin.sum_univ_eq_sum_range (fun i => C ((Algebra.lmul F A X).charpoly.coeff i) * Polynomial.X ^ i)
      (finrank F A))

private def companionEvaluation (X : A) :
    AdjoinRoot (polynomialOfCoefficients (charpolyCoefficients F X)) →ₐ[F] A :=
  Ideal.Quotient.liftₐ _ (aeval X) (by
    intro r hr
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hr
    rw [hs, map_mul, polynomialOfCoefficients_charpolyCoefficients, aeval_charpoly_lmul, zero_mul])

@[simp] private theorem companionEvaluation_root (X : A) :
    companionEvaluation (F := F) X (AdjoinRoot.root _) = X := by
  exact aeval_X X

/-- At a base element `X₀`, there is a clopen neighbourhood in characteristic-coefficient
space and a continuous family of polynomial expressions giving roots of a fixed separable
polynomial. The selected root at `X₀` is semisimple and differs from `X₀` by a nilpotent. -/
def SemisimplePolynomialSelectorStatement : Prop :=
  ∀ (F : Type u) [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [PerfectField F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A],
    0 < finrank F A → ∀ X₀ : A, ∃ (p : F[X]), p.Separable ∧
    ∃ S : A, (Algebra.lmul F A S).IsSemisimple ∧ IsNilpotent (X₀ - S) ∧
    ∃ (U : Set (Fin (finrank F A) → F))
      (c : (Fin (finrank F A) → F) → (Fin (finrank F A) → F)),
      IsClopen U ∧ charpolyCoefficients F X₀ ∈ U ∧ ContinuousOn c U ∧
      aeval X₀ (coefficientRootPolynomial (c (charpolyCoefficients F X₀))) = S ∧
      ∀ X : A, charpolyCoefficients F X ∈ U →
        aeval (aeval X (coefficientRootPolynomial (c (charpolyCoefficients F X)))) p = 0

theorem semisimplePolynomialSelector : SemisimplePolynomialSelectorStatement.{u, v} := by
  intro F _ _ _ _ A _ _ _ hn X₀
  let b₀ := charpolyCoefficients F X₀
  let q := polynomialOfCoefficients b₀
  let : FiniteDimensional F (AdjoinRoot q) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux' (polynomialOfCoefficients_isMonicOfDegree b₀).monic)
  let x := AdjoinRoot.root q
  obtain ⟨y, _, hyss, hyN, _⟩ := exists_semisimple_part (F := F) x
  let p := minpoly F (Algebra.lmul F (AdjoinRoot q) y)
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hyss.minpoly_squarefree
  have hy : aeval y p = 0 := by
    apply Algebra.lmul_injective (R := F)
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval F _
  let S := companionEvaluation (F := F) X₀ y
  have hS : aeval S p = 0 := by
    rw [show S = companionEvaluation (F := F) X₀ y from rfl,
      aeval_algHom_apply (companionEvaluation (F := F) X₀), hy, map_zero]
  have hSS : (Algebra.lmul F A S).IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree (by
      rw [aeval_algHom_apply, hS, map_zero])
  have hSN : IsNilpotent (X₀ - S) := by
    have h := hyN.map (companionEvaluation (F := F) X₀)
    rw [map_sub] at h
    change IsNilpotent (companionEvaluation (F := F) X₀ (AdjoinRoot.root
      (polynomialOfCoefficients (charpolyCoefficients F X₀))) - S) at h
    rwa [companionEvaluation_root] at h
  obtain ⟨U, hU, hb₀, c, hc, hc₀, hcroot⟩ := separableCoefficientRoot F _ hn p hp b₀ y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU _ hb₀
  refine ⟨p, hp, S, hSS, hSN, Metric.ball b₀ r, c, IsUltrametricDist.isClopen_ball b₀ r,
    Metric.mem_ball_self hr, hc.mono hball, ?_, ?_⟩
  · have h := congrArg (companionEvaluation (F := F) X₀) hc₀
    rwa [← aeval_algHom_apply, companionEvaluation_root] at h
  · intro X hX
    have h := congrArg (companionEvaluation (F := F) X) (hcroot _ (hball hX))
    rwa [← aeval_algHom_apply, ← aeval_algHom_apply, companionEvaluation_root, map_zero] at h

end Langlands.HarmonicAnalysis.UnitConjugation
