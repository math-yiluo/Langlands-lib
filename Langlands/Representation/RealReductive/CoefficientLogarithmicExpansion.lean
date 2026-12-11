import Langlands.Representation.RealReductive.CoefficientLogarithmicTerms
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Normalized coefficient expansions from logarithmic series -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open Langlands.Analysis

universe u v i j w x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {I : Type i} {J : Type j} [Fintype I] [Fintype J] [DecidableEq J]

/-- The normalized weight of a central and root logarithmic monomial. -/
def normalizedLogarithmicWeight (L : P.splitPart →ₗ[ℝ] (I ⊕ J → ℝ))
    (μ : I → ℂ) (κ : J → ℂ) : P.ComplexDual :=
  coordinateWeight L (Sum.elim μ κ) + ParabolicPair.ComplexDual.ofReal P P.rho

omit [DecidableEq J] in
private theorem coordinateWeight_injective {A : Type*} [Fintype A]
    (L : P.splitPart ≃ₗ[ℝ] (A → ℝ)) :
    Function.Injective (coordinateWeight L.toLinearMap) := by
  classical
  intro μ κ h
  funext i
  have h' := congrArg (fun ℓ : P.ComplexDual => ℓ (L.symm (Pi.single i (1 : ℝ)))) h
  simp only [coordinateWeight_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h'
  have eval (θ : A → ℂ) : (∑ j, θ j * ((Pi.single i 1 : A → ℝ) j : ℂ)) = θ i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [eval, eval] at h'
  exact h'

omit [DecidableEq J] in
theorem normalizedLogarithmicWeight_add (L : P.splitPart →ₗ[ℝ] (I ⊕ J → ℝ))
    (μ : I → ℂ) (κ d : J → ℂ) :
    normalizedLogarithmicWeight L μ (κ + d) =
      normalizedLogarithmicWeight L μ κ + coordinateWeight L (Sum.elim 0 d) := by
  apply DFunLike.ext
  intro H
  change coordinateWeight L (Sum.elim μ (κ + d)) H + (P.rho H : ℂ) =
    (coordinateWeight L (Sum.elim μ κ) H + (P.rho H : ℂ)) +
      coordinateWeight L (Sum.elim 0 d) H
  simp only [coordinateWeight_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, zero_mul, Finset.sum_const_zero,
    zero_add]
  abel

omit [DecidableEq J] in
private theorem normalizedLogarithmicWeight_nat_injective (L : P.splitPart ≃ₗ[ℝ] (I ⊕ J → ℝ))
    (μ : I → ℂ) (κ : J → ℂ) :
    Function.Injective (fun n : J → ℕ => normalizedLogarithmicWeight L.toLinearMap μ
      (fun j => κ j + (n j : ℂ))) := by
  intro n n' h
  have h' := coordinateWeight_injective L (add_right_cancel h)
  funext j
  have h'' := congrFun h' (Sum.inr j)
  simp only [Sum.elim_inr, add_right_inj] at h''
  exact Nat.cast_injective h''

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℂ V] {X : Type x}

/-- Scalar evaluation of a mixed logarithmic series gives an absolutely summable normalized
coefficient expansion. Its support is covered by finitely many natural shifts of the
root-coordinate weights. -/
theorem exists_of_absoluteLogarithmicSliceSeries (L : P.splitPart ≃ₗ[ℝ] (I ⊕ J → ℝ))
    (eval : X → V →L[ℂ] ℂ) (r : J → ℝ) {F : (I ⊕ J → ℂ) → V}
    (hF : HasAbsoluteLogarithmicSliceSeries r F) :
    ∃ E : CoefficientExpansion P X,
      (∀ H : P.splitPart, (∀ j, L H (Sum.inr j) < r j) → ∀ a : X,
        Summable (fun ν => ‖E.term ν a H‖) ∧
          HasSum (fun ν => E.term ν a H) (eval a (F (fun k => (L H k : ℂ))))) ∧
      ∃ (B : Set P.ComplexDual), B.Finite ∧ ∀ ν ∈ E.exponents,
        ∃ μ ∈ B, ∃ n : J → ℕ, ν = μ + coordinateWeight L.toLinearMap
          (Sum.elim 0 (fun j => (n j : ℂ))) := by
  classical
  obtain ⟨m, μ, d, g, hg, hsum⟩ := hF
  choose s κ b c hc using hg
  let B := Σ l : Fin m, s l
  let T := Σ l : Fin m, s l × (J → ℕ)
  let base (p : B) := normalizedLogarithmicWeight L.toLinearMap (μ p.1) (κ p.1 p.2)
  let freq (p : T) := normalizedLogarithmicWeight L.toLinearMap (μ p.1)
    (fun j => κ p.1 p.2.1 j + (p.2.2 j : ℂ))
  have hfibers (ν : P.ComplexDual) : Finite {p // freq p = ν} := by
    apply Finite.of_injective (fun p : {p // freq p = ν} => (⟨p.1.1, p.1.2.1⟩ : B))
    rintro ⟨⟨l, a, n⟩, h⟩ ⟨⟨l', a', n'⟩, h'⟩ he
    have hl := congrArg Sigma.fst he
    dsimp at hl
    subst l'
    have ha := sigma_mk_injective he
    change a = a' at ha
    subst a'
    have hn := normalizedLogarithmicWeight_nat_injective L (μ l) (κ l a) (h.trans h'.symm)
    exact Subtype.ext (congrArg (fun n => (⟨l, a, n⟩ : T)) hn)
  let q (p : T) (a : X) := logarithmicTermPolynomial L.toLinearMap (d p.1)
    (b p.1 p.2.1) (fun k => c p.1 p.2.1 k p.2.2) (eval a).toLinearMap
  let degree (p : B) := (∑ i, d p.1 i) + ∑ j, b p.1 p.2 j
  let N := Finset.univ.sup degree
  have hdegree (p : T) (a : X) : (q p a).totalDegree ≤ N :=
    (totalDegree_logarithmicTermPolynomial_le _ _ _ _ _).trans
      (Finset.le_sup (f := degree) (Finset.mem_univ (⟨p.1, p.2.1⟩ : B)))
  refine ⟨ofFiniteFibers freq q hfibers N hdegree, ?_, range base, finite_range base, ?_⟩
  · intro H hH a
    let z (i : I) := (L H (Sum.inl i) : ℂ)
    let w (j : J) := (L H (Sum.inr j) : ℂ)
    have hw : w ∈ logarithmicDomain r := by simpa [logarithmicDomain, w] using hH
    let factor (l : Fin m) := coordinateExponentialMonomial (μ l) (d l) z
    let term (l : Fin m) (p : s l × (J → ℕ)) :=
      logarithmicSeriesTerm (κ l p.1) (b l p.1) (c l p.1) p.2 w
    let scalar (p : T) := eval a (factor p.1 • term p.1 p.2)
    have heq (p : T) : polynomialTerm (freq p) (q p a) H = scalar p :=
      polynomialTerm_logarithmicTermPolynomial _ _ _ _ _ _ _ _ _
    have habs : Summable fun p => ‖scalar p‖ := by
      apply (summable_sigma_of_nonneg fun p => norm_nonneg (scalar p)).2
      refine ⟨fun l => ?_, (hasSum_fintype _).summable⟩
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        ((hc l w hw).2.mul_left (‖eval a‖ * ‖factor l‖))
      exact ((eval a).le_opNorm _).trans_eq (by rw [norm_smul, mul_assoc])
    have hl (l : Fin m) : HasSum (fun p => scalar ⟨l, p⟩) (eval a (factor l • g l ⟨w, hw⟩)) :=
      (eval a).hasSum ((hc l w hw).1.const_smul (factor l))
    have htotal : HasSum scalar (eval a (F fun k => (L H k : ℂ))) := by
      have hjoin : logarithmicSystemSlice z w = fun k => (L H k : ℂ) := by
        funext k
        cases k <;> rfl
      have hfinite : HasSum (fun l => eval a (factor l • g l ⟨w, hw⟩))
          (eval a (F fun k => (L H k : ℂ))) := by
        rw [← hjoin, hsum z ⟨w, hw⟩, map_sum]
        exact hasSum_fintype _
      have h := habs.of_norm.hasSum
      exact (h.sigma hl).unique hfinite ▸ h
    apply hasSum_ofFiniteFibers
    · simpa only [heq] using habs
    · simpa only [heq] using htotal
  · intro ν hν
    obtain ⟨p, hp⟩ := exponents_ofFiniteFibers_subset_range freq q hfibers N hdegree hν
    refine ⟨base ⟨p.1, p.2.1⟩, mem_range_self _, p.2.2, ?_⟩
    rw [← hp]
    exact normalizedLogarithmicWeight_add _ _ _ _

end Langlands.RealReductive.CoefficientExpansion
