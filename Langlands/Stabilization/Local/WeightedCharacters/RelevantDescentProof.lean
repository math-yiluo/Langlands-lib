import Langlands.Stabilization.Local.WeightedCharacters.RelevantDescent
import Langlands.Stabilization.Local.WeightedCharacters.EndoscopicComparisonProof
import Langlands.Stabilization.Local.WeightedCharacters.DescentFibreProof

/-! # Proof of descent from a relevant inducing Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Coefficient Weighted MeasureTheory Classical Finset

universe u v w k r i e y

variable {W : Type k} [Group W] [TopologicalSpace W] {Z : Type} [CommGroup Z]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Λ : Type w} (P : RelevantCentres W Z E Λ)

lemma Elliptic.weight_ne_zero (G M : Elliptic W) : G.weight M ≠ 0 := by
  rw [Elliptic.weight, iLevi, ite_eq_left G.elliptic, Rat.cast_ne_zero]
  exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr G.finiteOrder))
    (Nat.cast_ne_zero.mpr M.finiteOrder)

namespace RelevantCentres

omit [FiniteDimensional ℝ E] in
lemma exists_extension (hc : P.Compatible) (l : Λ) (t : P.T ⧸ P.C l) (ht : t ∈ P.lower l) :
    ∃ s ∈ P.upper, P.project l s = (1, t) := by
  have hp := descentFibre.{e} P.T P.A P.B (P.C l) (P.spans l) (P.ker l) (P.finite l)
  obtain ⟨x, hx⟩ := hp.1 (1, t)
  have he : P.project l (QuotientGroup.mk x) = (1, t) := (hp.2.2.1 x).trans hx
  refine ⟨_, (hc.2.2.2.2 l _ ?_).1, he⟩
  rw [occurs, he]
  exact ⟨rfl, ht⟩

lemma fixed_sum (hc : P.Compatible) (l : Λ) (a : (P.T ⧸ P.C l) → ℂ) :
    (∑ s ∈ P.upper, (P.G s).weight P.M *
      (if P.occurs l s then (P.eCoeff l s : ℂ) * a (P.project l s).2 else 0)) =
      (P.d l : ℂ) * ∑ t ∈ P.lower l, (P.L l t).weight P.R * a t := by
  obtain ⟨hb, hm, hg, hl, hs⟩ := hc
  obtain ⟨U, hU, -, hD⟩ := (descentFibre.{e} P.T P.A P.B (P.C l) (P.spans l)
    (P.ker l) (P.finite l)).2.2.2 {1} (P.lower l)
  simp only [mem_singleton] at hU
  change ∀ s, s ∈ U ↔ P.occurs l s at hU
  have hsub : U ⊆ P.upper := fun s h => (hs l s ((hU s).mp h)).1
  have heq := (hD P.D (fun _ => P.F) (P.H l) (fun _ _ => hb)
    (fun t ht => (hl l t ht).2) (fun s h => ⟨(hg s (hsub h)).2.1,
      (hs l s ((hU s).mp h)).2, (hg s (hsub h)).2.2⟩)).2
      P.aG P.aR P.aM (P.aL l) (P.complementary l) (fun _ => 1) a
  have hL : (∑ t ∈ P.lower l, (P.L l t).weight P.R * a t) =
      sumTranslates (P.C l) (P.lower l) (P.H l) a :=
    sum_congr rfl fun t ht => congrArg (· * a t) (hl l t ht).1
  have hM : sumTranslates P.B {1} (fun _ => P.F) (fun _ => 1) = P.M.weight P.R := by
    rw [sumTranslates, sum_singleton, mul_one, hm]
  rw [hM] at heq
  apply mul_left_cancel₀ (P.M.weight_ne_zero P.R)
  rw [hL, ← mul_assoc, mul_comm (P.M.weight P.R) (P.d l : ℂ), d, ← heq, mul_sum]
  refine Eq.trans (sum_subset hsub ?_).symm ?_
  · intro s _ h
    rw [ite_eq_right (mt (hU s).mpr h), mul_zero, mul_zero]
  · refine sum_congr rfl fun s h => ?_
    rw [ite_eq_left ((hU s).mp h), ← mul_assoc, ← Elliptic.weight_factor,
      (hg s (hsub h)).1]
    simp only [eCoeff, project, mul_one]

end RelevantCentres

variable {P} {Ω : Type i} [PartialOrder Ω] [Fintype Ω] {R : Spectrum.{u,v,k,r,i} W Ω}
    (C : RelevantTests P R) {Y : Type y} [MeasurableSpace Y]
    (μ : Measure Y) (J : Y → ∀ h, (R.B h).Test →ₗ[ℂ] ℂ) (f : C.source.Q)

namespace RelevantTests

omit [FiniteDimensional ℝ E] in
lemma integrate_inducing (l : Λ) (hi : ∀ t ∈ P.lower l, Integrable (C.lowerValue J f l t) μ) :
    Integrable (C.inducing J f l) μ ∧ (∫ y, C.inducing J f l y ∂μ) =
    ∑ t ∈ P.lower l, (P.L l t).weight P.R * ∫ y, C.lowerValue J f l t y ∂μ := by
  have h : ∀ t ∈ P.lower l, Integrable (fun y => (P.L l t).weight P.R * C.lowerValue J f l t y) μ :=
    fun t ht => (hi t ht).const_mul _
  refine ⟨integrable_finsetSum (P.lower l) h, ?_⟩
  unfold inducing
  rw [integral_finsetSum (P.lower l) h]
  exact sum_congr rfl fun t _ => integral_const_mul _ _

variable [Fintype Λ]

lemma stable_expansion (hd : C.StableDescent μ J f)
    (hr : ∀ l s, P.occurs l s → C.restrict l s (C.upperInput f s) = C.lowerInput f l (P.project l s).2) :
    C.induced f = ∑ l, ∑ s ∈ P.upper, (P.G s).weight P.M *
      (if P.occurs l s then (P.eCoeff l s : ℂ) *
        ∫ y, C.lowerValue J f l (P.project l s).2 y ∂μ else 0) := by
  rw [induced, sum_comm (s := (univ : Finset Λ))]
  refine sum_congr rfl fun s hs => ?_
  rw [hd s hs, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  by_cases ho : P.occurs l s
  · simp only [ite_eq_left ho, hr l s ho, lowerValue]
  · simp only [ite_eq_right ho]

end RelevantTests

theorem relevantDescent : RelevantDescentStatement.{u,v,w,k,r,i,e,y} := by
  intro W _ _ Z _ E _ _ _ Λ _ P hc
  refine ⟨P.exists_extension hc, P.fixed_sum hc, ?_⟩
  intro Ω _ _ R C Y _ μ J f hd hr hi
  refine ⟨fun l => (C.integrate_inducing μ J f l (hi l)).1, ?_⟩
  rw [C.stable_expansion μ J f hd hr]
  refine sum_congr rfl fun l _ => ?_
  rw [(C.integrate_inducing μ J f l (hi l)).2]
  exact P.fixed_sum hc l (fun t => ∫ y, C.lowerValue J f l t y ∂μ)

end Langlands.Stabilization.Local.WeightedCharacters
