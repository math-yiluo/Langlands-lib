import Langlands.Automorphic.Unramified.WeakInductionExistence
import Langlands.BaseChange.SatakeCharacter
import Langlands.Global.FiniteAdelicGL.PadicComparison
import Langlands.Representation.Unramified.WeakTransfer

/-! # Satake labels of induced Euler polynomials -/

noncomputable section

set_option autoImplicit false

open Polynomial
open Langlands.BaseChange Langlands.Correspondence Langlands.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField

namespace Langlands.Unramified.SpectralSystem

universe u v

variable {K : Type u} {L : Type v} [Field K] [NumberField K]
  [Field L] [NumberField L] [Algebra K L] {m : ℕ}

theorem inducedEulerPolynomial_eval_zero (P : SpectralSystem (FinitePlace L) m)
    (p : FinitePlace K) (hP : ∀ w : FinitePlacesAbove L p, w.1 ∉ P.exceptional) :
    (P.inducedEulerPolynomial p hP).eval 0 = 1 := by
  rw [inducedEulerPolynomial, eval_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  have hw := (Ideal.inertiaDeg_pos w.1.asIdeal (𝓞 K)).ne'
  simp [eval_comp, zero_pow hw]

theorem inducedEulerPolynomial_natDegree (P : SpectralSystem (FinitePlace L) m)
    (p : FinitePlace K) (hP : ∀ w : FinitePlacesAbove L p, w.1 ∉ P.exceptional)
    (hUnram : ∀ w : FinitePlacesAbove L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    (P.inducedEulerPolynomial p hP).natDegree = m * Module.finrank K L := by
  classical
  have hdeg := finitePlacesAbove_sum_ramification_inertia (L := L) p
  simp only [hUnram, one_mul] at hdeg
  rw [inducedEulerPolynomial, natDegree_prod _ _]
  · simp_rw [← expand_eq_comp_X_pow, natDegree_expand, eulerPolynomial_natDegree]
    rw [← Finset.mul_sum, hdeg]
  · intro w _
    rw [← expand_eq_comp_X_pow]
    exact (expand_ne_zero (Ideal.inertiaDeg_pos w.1.asIdeal (𝓞 K))).2
      (P.eulerPolynomial_ne_zero w.1 (hP w))

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- At an unramified base place where all upper spectra are defined, the
induced Euler polynomial gives a Satake character at the induced rank. -/
def CyclicInductionFibreSatakeLabelsStatement : Prop :=
  ∀ (K : Type u) (L : Type v) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] (r n : ℕ), n + 1 = (r + 1) * Module.finrank K L →
  ∀ (P : SpectralSystem (FinitePlace L) (r + 1)) (p : FinitePlace K)
    (hP : ∀ w : FinitePlacesAbove L p, w.1 ∉ P.exceptional),
    (∀ w : FinitePlacesAbove L p, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) →
    ∃ (s : Eigenvalues (n + 1))
      (ω : SphericalHeckeAlgebra (CompletionPadic.padicField p) n →ₐ[ℂ] ℂ),
      s.eulerPolynomial = P.inducedEulerPolynomial p hP ∧
      IsSatakeCharacter (CompletionPadic.padicField p) n s ω

theorem cyclicInductionFibreSatakeLabels : CyclicInductionFibreSatakeLabelsStatement.{u, v} := by
  intro K L _ _ _ _ _ r n hn P p hP hUnram
  obtain ⟨s, hs⟩ := Eigenvalues.exists_eulerPolynomial_of_natDegree_eq
    (P.inducedEulerPolynomial p hP) (P.inducedEulerPolynomial_eval_zero p hP)
    ((P.inducedEulerPolynomial_natDegree p hP hUnram).trans hn.symm)
  obtain ⟨ω, hω⟩ := (satakeCharacter _ (CompletionPadic.padicField p) n).1 s
  exact ⟨s, ω, hs, hω⟩

end Langlands.Unramified.SpectralSystem
