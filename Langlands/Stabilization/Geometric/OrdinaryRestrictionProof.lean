import Langlands.Stabilization.Geometric.OrdinaryRestriction
import Langlands.Stabilization.Descent.CoefficientEquationsProof

/-! # The MW class distribution and the ordinary orbital residual -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u

namespace Langlands.Stabilization

open Langlands.Stabilization.Geometric GeometricRange
open Descent.GeometricCoefficients

namespace Descent.GeometricCoefficients.System.OrdinaryRestriction

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} {i : S.Inner} {O : (S.input i.val).Class}
    {A : CoefficientCase.{0,0,0,0} F} {P : Finset (A.ζ.Part A.V)}
    {f : (S.input i.val).ordinary.Q} {t : A.T.space}
    (H : S.OrdinaryRestriction i O A P f t)

/-- Evaluate an extended test at a pair over its own representative. -/
private theorem old (hm : A.C.proper.Matches) (e : A.C.proper.reps.Index)
    (g : (A.C.proper.aux e).tests.space) (h : (A.C.proper.aux e).Match t g)
    (x : A.C.proper.Pair) (δ : A.D.ΔE) (hx : (A.C.proper.aux x.1).image x.2 = some δ)
    (he : e = x.1) : A.auxiliaryAt e g x = A.D.endoscopic δ t := by
  subst e
  simp [CoefficientCase.auxiliaryAt, (hm _).2 t g h x.2, hx]

/-- Sum over the MW data for one fixed preimage in the ordinary fibre. -/
private theorem row (hm : A.C.proper.Matches) (p : A.ζ.Part A.V)
    (x : A.C.proper.Fibre p) :
    (∑ j, (Coefficient.mwCoefficient ((S.family i.val).term j).globalData : ℂ) *
      (A.C.lowerFibre orbital p x *
        A.auxiliaryAt (H.σ j) (H.extend j (S.lowerTest i j f)) x.val.1)) =
      A.C.lowerFibre orbital p x * (A.C.weight x * (A.C.pullback x).val t) := by
  change _ = _ * (_ * A.D.endoscopic ⟨p, x.val.2⟩ t)
  by_cases hx : x.val.1.1 ∈ Set.range H.σ
  · obtain ⟨j, hj⟩ := hx
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [old hm _ _ (H.transfer j) _ _ x.property hj, H.weight]
      unfold CoefficientFamilies.weight
      rw [hj, mul_left_comm]
    · intro k _ hk
      have hn : H.σ k ≠ x.val.1.1 := fun he => hk (H.σ.injective (he.trans hj.symm))
      simp [CoefficientCase.auxiliaryAt, hn]
  · rw [H.ramified _ hx _ _ x.property, mul_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro j _
    have hn : H.σ j ≠ x.val.1.1 := fun he => hx ⟨j, he⟩
    simp [CoefficientCase.auxiliaryAt, hn]

include H in
/-- Evaluate the recursion on the original test using its ordinary restriction. -/
theorem identify (hm : A.C.proper.Matches) :
    S.SA i O f = A.residualOn P t := by
  have hs : S.SA i = (S.input i.val).invariant -
      S.transferred (fun k => (S.input k).lift) i.val (fun j => S.SA (S.child i.val j)) :=
    S.stableWith_satisfies _ i
  rw [hs, Pi.sub_apply, LinearMap.sub_apply, H.invariant]
  simp only [CoefficientCase.residualOn, Submodule.coe_sub, LinearMap.sub_apply,
    Finset.sum_sub_distrib]
  congr 1
  simp only [transferred, Term.contribution, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul, LinearMap.dualMap_apply, H.lower, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  simp only [CoefficientFamilies.properSum, CoefficientFibre.proper,
    Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
    Submodule.coe_smul_of_tower, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun x _ => H.row hm p x

end Descent.GeometricCoefficients.System.OrdinaryRestriction

/-- Identify the ordinary residual and compare two restrictions modulo stably null tests. -/
theorem ordinaryRestriction : OrdinaryRestrictionStatement.{u} := by
  intro F _ _ V S A hm P i O f t H
  refine ⟨H.identify hm, ?_⟩
  intro hG hP j R g t' H' htest
  rw [H.identify hm, H'.identify hm]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h := LinearMap.mem_ker.mp (((hP p hp).2 hG).1 htest)
  rw [map_sub] at h
  exact sub_eq_zero.mp h

end Langlands.Stabilization
