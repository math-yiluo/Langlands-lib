import Langlands.Analysis.MvPolynomialEvaluationSum
import Langlands.Representation.RealReductive.CoefficientLogarithmicTerms
import Langlands.Representation.RealReductive.CoefficientSeriesRegrouping
import Langlands.Representation.RealReductive.FaceRayDirection
import Langlands.Representation.RealReductive.StandardFaceSimpleCoordinates
import Mathlib.Algebra.MvPolynomial.Monad

/-! # Regrouping chamber expansions on regular face slices -/

noncomputable section

open Filter MvPolynomial

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

namespace ParabolicPair.StandardFace

variable (h : P₀.StandardFace P)

/-- Offsets for which a translate of the face split part meets the open chamber. -/
def regularFaceOffsets : Set P₀.splitPart :=
  {T | ∃ H, h.inclusion H + T ∈ P₀.openPositiveChamber}

theorem mem_regularFaceOffsets_iff (T : P₀.splitPart) :
    T ∈ h.regularFaceOffsets ↔
      ∀ i : h.vanishingSimpleRoots, 0 < (i.1 : Module.Dual ℝ P₀.splitPart) T := by
  constructor
  · rintro ⟨H, hH⟩ i
    simpa only [map_add, h.vanishingSimpleRoot_apply_inclusion i H, zero_add] using
      hH i.1 i.1.property.1
  · intro hT
    have hactive : ∀ᶠ t : ℝ in atTop, ∀ i : h.activeSimpleRoots,
        0 < (i.1 : Module.Dual ℝ P₀.splitPart) (h.inclusion (t • P.regularElement) + T) := by
      apply eventually_all.mpr
      intro i
      let α : Module.Dual ℝ P₀.splitPart := i.1
      have hpos : 0 < α (h.inclusion P.regularElement) := i.property
      filter_upwards [eventually_gt_atTop (-α T / α (h.inclusion P.regularElement))] with t ht
      change 0 < α (h.inclusion (t • P.regularElement) + T)
      simp only [map_add, map_smul, smul_eq_mul]
      linarith [(div_lt_iff₀ hpos).mp ht]
    obtain ⟨t, ht⟩ := hactive.exists
    refine ⟨t • P.regularElement, P₀.mem_openPositiveChamber_iff_simpleRestrictedRoots.mpr ?_⟩
    intro i
    by_cases hi : i ∈ h.activeSimpleRoots
    · exact ht ⟨i, hi⟩
    · let j : h.vanishingSimpleRoots := ⟨i, h.mem_vanishingSimpleRoots_iff.mpr hi⟩
      rw [map_add, h.vanishingSimpleRoot_apply_inclusion j, zero_add]
      exact hT j

end ParabolicPair.StandardFace

namespace CoefficientExpansion

variable (E₀ : CoefficientExpansion P₀ (R.maximalCompact × R.maximalCompact))
  (h : P₀.StandardFace P)

local notation "Pol" Q => MvPolynomial (Fin (Module.finrank ℝ (ParabolicPair.splitPart Q))) ℂ

private abbrev splitCoordinates (Q : ParabolicPair R) :=
  (Module.finBasis ℝ Q.splitPart).equivFun

private abbrev evalAtSplitPoint (Q : ParabolicPair R) (H : Q.splitPart) :=
  MvPolynomial.eval (fun i => (splitCoordinates Q H i : ℂ))

private def affineFaceCoordinate (T : P₀.splitPart)
    (i : Fin (Module.finrank ℝ P₀.splitPart)) : Pol P :=
  let c := (Module.finBasis ℝ P₀.splitPart).coord i
  C (c T : ℂ) + linearPolynomial (ParabolicPair.ComplexDual.ofReal P (c.comp h.inclusion))

private theorem totalDegree_affineFaceCoordinate_le (T : P₀.splitPart)
    (i : Fin (Module.finrank ℝ P₀.splitPart)) :
    (affineFaceCoordinate h T i).totalDegree ≤ 1 :=
  (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_linearPolynomial_le _))

private theorem eval_affineFaceCoordinate (T : P₀.splitPart) (H : P.splitPart)
    (i : Fin (Module.finrank ℝ P₀.splitPart)) :
    evalAtSplitPoint P H (affineFaceCoordinate h T i) =
      (splitCoordinates P₀ (h.inclusion H + T) i : ℂ) := by
  let c := (Module.finBasis ℝ P₀.splitPart).coord i
  change evalAtSplitPoint P H (C (c T : ℂ) + linearPolynomial (ParabolicPair.ComplexDual.ofReal P
    (c.comp h.inclusion))) = (c (h.inclusion H + T) : ℂ)
  have he : evalAtSplitPoint P H (linearPolynomial (ParabolicPair.ComplexDual.ofReal P
      (c.comp h.inclusion))) = (c (h.inclusion H) : ℂ) := by
    change _ = (ParabolicPair.ComplexDual.ofReal P (c.comp h.inclusion)) H
    simpa only [evalAtSplitPoint, splitCoordinates, Module.Basis.equivFun_apply] using
      eval_linearPolynomial (ParabolicPair.ComplexDual.ofReal P (c.comp h.inclusion)) H
  rw [map_add, eval_C, he, map_add, Complex.ofReal_add]
  exact add_comm _ _

private def weightedFacePolynomial (ν : P₀.ComplexDual) (k : R.maximalCompact × R.maximalCompact)
    (T : P₀.splitPart) : Pol P :=
  Complex.exp (ν T - (P₀.rho T : ℂ)) • bind₁ (affineFaceCoordinate h T) (E₀.polynomial ν k)

private theorem totalDegree_weightedFacePolynomial_le (ν : P₀.ComplexDual)
    (k : R.maximalCompact × R.maximalCompact) (T : P₀.splitPart) :
    (E₀.weightedFacePolynomial h ν k T).totalDegree ≤ E₀.degreeBound := by
  unfold weightedFacePolynomial
  refine (totalDegree_smul_le _ _).trans ?_
  change ((E₀.polynomial ν k).eval₂ C (affineFaceCoordinate h T)).totalDegree ≤ E₀.degreeBound
  rw [eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    ∑ i ∈ m.support, ((affineFaceCoordinate h T i) ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i := by
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            ((affineFaceCoordinate h T i) ^ m i).totalDegree
                ≤ m i * (affineFaceCoordinate h T i).totalDegree := totalDegree_pow _ _
            _ ≤ m i * 1 := Nat.mul_le_mul_left _ (totalDegree_affineFaceCoordinate_le h T i)
            _ = m i := mul_one _
    _ ≤ (E₀.polynomial ν k).totalDegree := le_totalDegree hm
    _ ≤ E₀.degreeBound := E₀.totalDegree_le ν k

private theorem eval_weightedFacePolynomial_mul_exp (ν : P₀.ComplexDual)
    (k : R.maximalCompact × R.maximalCompact) (T : P₀.splitPart) (H : P.splitPart) :
    evalAtSplitPoint P H (E₀.weightedFacePolynomial h ν k T) *
      Complex.exp (h.restrictExponent ν H - (P.rho H : ℂ)) =
        E₀.term ν k (h.inclusion H + T) := by
  have hr : P₀.rho (h.inclusion H) = P.rho H := DFunLike.congr_fun h.restrictRoot_rho H
  have hν : h.restrictExponent ν H = ν (h.inclusion H) := rfl
  have hev : evalAtSplitPoint P H (bind₁ (affineFaceCoordinate h T) (E₀.polynomial ν k)) =
      E₀.coefficient ν k (h.inclusion H + T) := by
    change (aeval _) (bind₁ _ _) = _
    rw [aeval_bind₁]
    change eval (fun i => evalAtSplitPoint P H (affineFaceCoordinate h T i))
      (E₀.polynomial ν k) = _
    simp only [eval_affineFaceCoordinate, coefficient, splitCoordinates, Module.Basis.equivFun_apply]
  rw [weightedFacePolynomial, smul_eq_C_mul, map_mul, eval_C, hev, term,
    mul_comm (Complex.exp (ν T - (P₀.rho T : ℂ))), mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [hν, map_add, Complex.ofReal_add, hr]
  ring

variable {f : G → ℂ}

private theorem exists_regroupedFacePolynomial (hE₀ : E₀.IsChamberExpansion f)
    (μ : P.ComplexDual) (k : R.maximalCompact × R.maximalCompact) (T : h.regularFaceOffsets) :
    ∃ q : Pol P, q.totalDegree ≤ E₀.degreeBound ∧
      ∀ H : P.splitPart,
        HasSum (fun ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ} =>
          E₀.term ν.1 k (h.inclusion H + T.1))
          (evalAtSplitPoint P H q * Complex.exp (μ H - (P.rho H : ℂ))) := by
  let L := splitCoordinates P
  let U := (fun x => h.inclusion (L.symm x) + T.1) ⁻¹' P₀.openPositiveChamber
  have hU : IsOpen U := P₀.isOpen_openPositiveChamber.preimage
    ((h.inclusion.continuous_of_finiteDimensional.comp L.symm.continuous_of_finiteDimensional).add
      continuous_const)
  obtain ⟨H₀, hH₀⟩ := T.property
  have hne : U.Nonempty := ⟨L H₀, by
    change h.inclusion (L.symm (L H₀)) + T.1 ∈ P₀.openPositiveChamber
    rwa [LinearEquiv.symm_apply_apply]⟩
  let p (ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ}) :=
    E₀.weightedFacePolynomial h ν.1 k T.1
  obtain ⟨q, hq, hsum⟩ := Langlands.Analysis.exists_hasSum_eval_of_bounded_totalDegree p
    E₀.degreeBound hU hne (fun ν => E₀.totalDegree_weightedFacePolynomial_le h ν.1 k T.1)
    (by
      intro x hx
      let H := L.symm x
      change h.inclusion H + T.1 ∈ P₀.openPositiveChamber at hx
      have hcoord : L H = x := L.apply_symm_apply x
      have heval (ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ}) :
          eval (fun i => (x i : ℂ)) (p ν) =
            E₀.term ν.1 k (h.inclusion H + T.1) *
              (Complex.exp (μ H - (P.rho H : ℂ)))⁻¹ := by
        apply (eq_mul_inv_iff_mul_eq₀ (Complex.exp_ne_zero _)).mpr
        rw [← hcoord]
        simpa only [p, ν.property] using E₀.eval_weightedFacePolynomial_mul_exp h ν.1 k T.1 H
      simp_rw [heval, norm_mul]
      exact ((hE₀ _ hx k).1.subtype _).mul_right _)
  refine ⟨q, hq, fun H => ?_⟩
  have hterm (ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ}) :
      evalAtSplitPoint P H (p ν) * Complex.exp (μ H - (P.rho H : ℂ)) =
        E₀.term ν.1 k (h.inclusion H + T.1) := by
    simpa only [p, ν.property] using E₀.eval_weightedFacePolynomial_mul_exp h ν.1 k T.1 H
  have hs := (hsum (L H)).2.mul_right (Complex.exp (μ H - (P.rho H : ℂ)))
  change HasSum (fun ν => evalAtSplitPoint P H (p ν) * Complex.exp (μ H - (P.rho H : ℂ)))
    (evalAtSplitPoint P H q * Complex.exp (μ H - (P.rho H : ℂ))) at hs
  simpa only [hterm] using hs

/-- The polynomial expansion obtained by grouping the minimal-chamber terms by their
restricted exponents on each regular slice of the face. -/
def regularFaceRegrouping (hE₀ : E₀.IsChamberExpansion f) :
    CoefficientExpansion P ((R.maximalCompact × R.maximalCompact) × h.regularFaceOffsets) where
  polynomial μ a := (E₀.exists_regroupedFacePolynomial h hE₀ μ a.1 a.2).choose
  degreeBound := E₀.degreeBound
  totalDegree_le μ a := (E₀.exists_regroupedFacePolynomial h hE₀ μ a.1 a.2).choose_spec.1

theorem hasSum_fiber_regularFaceRegrouping (hE₀ : E₀.IsChamberExpansion f)
    (μ : P.ComplexDual) (k : R.maximalCompact × R.maximalCompact)
    (T : h.regularFaceOffsets) (H : P.splitPart) :
    HasSum (fun ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ} =>
      E₀.term ν.1 k (h.inclusion H + T.1))
      ((E₀.regularFaceRegrouping h hE₀).term μ (k, T) H) :=
  (E₀.exists_regroupedFacePolynomial h hE₀ μ k T).choose_spec.2 H

theorem hasSum_regularFaceRegrouping (hE₀ : E₀.IsChamberExpansion f)
    (k : R.maximalCompact × R.maximalCompact) (T : h.regularFaceOffsets)
    (H : P.splitPart) (hH : h.inclusion H + T.1 ∈ P₀.openPositiveChamber) :
    (Summable fun μ => ‖(E₀.regularFaceRegrouping h hE₀).term μ (k, T) H‖) ∧
    HasSum (fun μ => (E₀.regularFaceRegrouping h hE₀).term μ (k, T) H)
      (f ((k.1 : G) * (P₀.splitPartExp (h.inclusion H + T.1) : G) * (k.2 : G))) := by
  obtain ⟨habs, hsum⟩ := hE₀ _ hH k
  simp_rw [← (E₀.hasSum_fiber_regularFaceRegrouping h hE₀ _ k T H).tsum_eq]
  exact ⟨summable_norm_tsum_fiberwise habs h.restrictExponent, hsum.tsum_fiberwise h.restrictExponent⟩

theorem exponents_regularFaceRegrouping_subset (hE₀ : E₀.IsChamberExpansion f) :
    (E₀.regularFaceRegrouping h hE₀).exponents ⊆ h.restrictExponent '' E₀.exponents := by
  rintro μ ⟨⟨k, T⟩, H, hc⟩
  by_contra hn
  have hz (ν : {ν : P₀.ComplexDual // h.restrictExponent ν = μ}) :
      E₀.term ν.1 k (h.inclusion H + T.1) = 0 := by
    have hz' : E₀.coefficient ν.1 k (h.inclusion H + T.1) = 0 := by
      by_contra hne
      exact hn ⟨ν.1, ⟨k, h.inclusion H + T.1, hne⟩, ν.property⟩
    rw [term, hz', zero_mul]
  have hsum := E₀.hasSum_fiber_regularFaceRegrouping h hE₀ μ k T H
  simp only [hz] at hsum
  exact (mul_ne_zero hc (Complex.exp_ne_zero _)) (hsum.unique hasSum_zero)

end CoefficientExpansion

end Langlands.RealReductive
