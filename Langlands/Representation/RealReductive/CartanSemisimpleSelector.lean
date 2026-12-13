import Batteries.Tactic.OpenPrivate
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimplePolynomialSelector
import Langlands.Representation.RealReductive.CartanClosedOrbit

/-! # Uniform control of conjugates on a semisimple slice -/

noncomputable section

set_option autoImplicit false

open Filter Topology Set Module Polynomial
open Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.HarmonicAnalysis.ConjugationDomain
open Langlands.BaseChange (polynomialOfCoefficients polynomialOfCoefficients_isMonicOfDegree)

namespace Langlands.RealReductive.RealReductiveGroup

open private companionEvaluation companionEvaluation_root from
  Langlands.HarmonicAnalysis.UnitConjugation.SemisimplePolynomialSelector

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]

private theorem exists_local_selector [Nontrivial A] (s : A)
    (hs : (Algebra.lmul ℝ A s).IsSemisimple) :
    ∃ c : A → Fin (finrank ℝ A) → ℝ, ContinuousAt c s ∧
      ∀ᶠ x in 𝓝 s, Commute s x → aeval x (coefficientRootPolynomial (c x)) = s := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  let : IsModuleTopology ℝ A := isModuleTopologyOfFiniteDimensional
  let b₀ := charpolyCoefficients ℝ s
  let q := polynomialOfCoefficients b₀
  let : FiniteDimensional ℝ (AdjoinRoot q) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasisAux' (polynomialOfCoefficients_isMonicOfDegree b₀).monic)
  obtain ⟨y, _, hyss, hyN, hyc⟩ := exists_semisimple_part (F := ℝ) (AdjoinRoot.root q)
  let p := minpoly ℝ (Algebra.lmul ℝ (AdjoinRoot q) y)
  have hp : p.Separable := PerfectField.separable_iff_squarefree.mpr hyss.minpoly_squarefree
  have hy : aeval y p = 0 := by
    apply Algebra.lmul_injective (R := ℝ)
    rw [← aeval_algHom_apply, map_zero]
    exact minpoly.aeval ℝ _
  let e := companionEvaluation (F := ℝ) s
  have he : e (AdjoinRoot.root q) = s := companionEvaluation_root s
  have hS : aeval (e y) p = 0 := by rw [aeval_algHom_apply, hy, map_zero]
  have hSS : (Algebra.lmul ℝ A (e y)).IsSemisimple :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree (by
      rw [aeval_algHom_apply, hS, map_zero])
  have hsy : s = e y := by
    have hc := hyc.map e
    have hn := hyN.map e
    rw [he] at hc
    rw [map_sub, he] at hn
    apply sub_eq_zero.mp
    apply Algebra.lmul_injective (R := ℝ)
    rw [map_zero]
    apply Module.End.eq_zero_of_isNilpotent_isSemisimple (hn.map (Algebra.lmul ℝ A))
    rw [map_sub]
    exact Module.End.IsSemisimple.sub_of_commute (hc.symm.map _) hs hSS
  obtain ⟨U, hU, hb₀, c, hc, hc₀, hcroot⟩ := separableCoefficientRoot ℝ _ finrank_pos p hp b₀ y hy
  let a := fun x : A => c (charpolyCoefficients ℝ x)
  have hb : Continuous (charpolyCoefficients (A := A) ℝ) := continuous_charpolyCoefficients
  have ha : ContinuousAt a s := (hc.continuousAt (hU.mem_nhds hb₀)).comp hb.continuousAt
  refine ⟨a, ha, ?_⟩
  let r (x : A) := aeval x (coefficientRootPolynomial (a x))
  have hr : ContinuousAt r s := by
    simp only [r, coefficientRootPolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X,
      ← Algebra.smul_def]
    exact tendsto_finsetSum _ fun i _ =>
      (((continuous_apply i).continuousAt.comp ha).smul (continuousAt_id.pow _)).tendsto
  have hrs : r s = s := by
    have h := congrArg e hc₀
    rw [← aeval_algHom_apply, he, ← hsy] at h
    exact h
  have ht : Tendsto r (𝓝 s) (𝓝 s) := by simpa only [hrs] using hr.tendsto
  filter_upwards [ht.eventually (eventually_eq_of_commute_aeval_eq_zero s hp (hsy.symm ▸ hS)),
    hb.continuousAt.eventually_mem (hU.mem_nhds hb₀)] with x hx hU' hcx
  apply hx
  · apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℝ) _ hcx
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨_, rfl⟩
  · have h := congrArg (companionEvaluation (F := ℝ) x) (hcroot _ hU')
    rw [← aeval_algHom_apply, ← aeval_algHom_apply, companionEvaluation_root, map_zero] at h
    exact h

/-- On the commutant of a semisimple element, conjugators taking a nearby point into
an assigned compact set take the base point into a fixed compact set as well. -/
theorem exists_compact_semisimple_conjugates (s : A)
    (hs : (Algebra.lmul ℝ A s).IsSemisimple) {K : Set A} (hK : IsCompact K) :
    ∃ B : Set A, IsCompact B ∧ ∀ᶠ x in 𝓝 s, Commute s x →
      ∀ e : A ≃ₐ[ℝ] A, e x ∈ K → e s ∈ B := by
  cases subsingleton_or_nontrivial A with
  | inl h => exact ⟨{s}, isCompact_singleton, Eventually.of_forall fun _ _ _ _ => Subsingleton.elim _ _⟩
  | inr h =>
    obtain ⟨c, hc, hr⟩ := exists_local_selector s hs
    obtain ⟨V, hV, hVc⟩ := exists_compact_mem_nhds (c s)
    let P (z : A × (Fin (finrank ℝ A) → ℝ)) := aeval z.1 (coefficientRootPolynomial z.2)
    have hP : Continuous P := by
      simp only [P, coefficientRootPolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X,
        ← Algebra.smul_def]
      fun_prop
    refine ⟨P '' (K ×ˢ V), (hK.prod hV).image hP, ?_⟩
    filter_upwards [hr, hc.eventually_mem hVc] with x hx hxV hcx e he
    exact ⟨(e x, c x), ⟨he, hxV⟩, (aeval_algHom_apply e.toAlgHom x _).trans (congrArg e (hx hcx))⟩

end Langlands.RealReductive.RealReductiveGroup
