import Langlands.Analysis.ConeAverageEstimate
import Langlands.Representation.RealReductive.CompactCartanRegularCones
import Langlands.Representation.RealReductive.CompactCartanTestEstimateReductionStatement

/-! # From integral bounds and radial identities to uniform derivative estimates -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open MeasureTheory MeasureTheory.Measure RealReductiveGroup Set
open Langlands.Analysis Langlands.Analysis.ConeAverage
open scoped NNReal ContDiff Pointwise

universe u v

set_option maxHeartbeats 2400000 in
/-- Uniform compact-test bounds via averages in finitely many inward cones. -/
theorem compactCartanTestEstimateReduction : CompactCartanTestEstimateReductionStatement.{u,v} := by
  classical
  intro hL hr 𝔸 _ _ _ _ _ G _ _ _ R hR h hh P hP d μ _ μH _ _ ν hν w
  let V := ↥(R.cartanZeroLieAlgebra h)
  let := borel (R.cartanZeroLieAlgebra h)
  have : BorelSpace (R.cartanZeroLieAlgebra h) := ⟨rfl⟩
  let m : Measure (R.cartanZeroLieAlgebra h) := Measure.addHaar
  have : m.IsAddHaarMeasure := by unfold m; infer_instance
  obtain ⟨U,hU,C,q,s,hL⟩ := hL 𝔸 G R hR h hh P hP d μ μH ν hν m
  obtain ⟨hf,b,hr⟩ := hr 𝔸 G R hR h hh P hP d μ μH ν hν
  obtain ⟨c,hc,hc1,S,hS,hdir⟩ := exists_regular_cones hR hh hP hU
  let A := {f : schwartzSubmodule d // HasCompactSupport f.val} × ↥(R.rhoCoverRegularSet h P)
  let I := List R.zeroGroupLieAlgebra × List R.zeroGroupLieAlgebra × {r : ℝ // 0 ≤ r}
  let p (i : I) (a : A) := schwartzSeminormFamily d i a.1.val
  have hp (i : I) (a : A) : 0 ≤ p i a := apply_nonneg _ _
  let F (a : A) := R.invariantIntegral h P ν a.1.val.val
  let H (a : A) := ‖R.rhoCoverIteratedDerivative h P w (F a) a.2.val‖
  suffices Controlled p H by
    obtain ⟨D,n,i,hi⟩ := this
    exact ⟨D,n,i,fun f hf x hx => hi (⟨f,hf⟩,⟨x,hx⟩)⟩
  let chart (x : R.rhoCover h P) (y : V) := x * R.rhoCoverExp hR hh.1 hP y
  let good (K : ↥S) : Set A := {a | ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ y ∈ K.val,
    t • y ∈ U ∧ ∀ α ∈ P, c * t ≤ ‖(R.cartanRootCharacter h α (chart a.2.val (t • y)).val.1 : ℂ) - 1‖}
  refine controlled_cover hp good (fun a => ?_) ?_
  · obtain ⟨K,hK,he⟩ := hdir a.2.val a.2.property
    exact ⟨⟨K,hK⟩,he⟩
  intro K
  obtain ⟨hK,hi⟩ := hS K.val K.property
  let B := ↥(good K)
  let Ω (a : B) : Set V := (chart a.val.2.val) ⁻¹' R.rhoCoverRegularSet h P
  let T (a : B) : V → ℂ := F a.val ∘ chart a.val.2.val
  have ho (a : B) : IsOpen (Ω a) := isOpen_rhoCoverRegularSet.preimage
    (continuous_const.mul (R.continuous_rhoCoverExp hR hh.1 hP))
  have hd (a : B) : ContDiffOn ℝ ∞ (T a) (Ω a) := fun y hy =>
    (contDiffAt_mul_rhoCoverExp hR hh.1 hP (hf _ a.val.1.property) a.val.2.val hy).contDiffWithinAt
  have ht (a : B) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : V) (hy : y ∈ K.val) : t ^ 2 • y ∈ Ω a := by
    rcases ht.1.eq_or_lt with he|ht0
    · subst t
      simp [Ω,chart,rhoCoverExp_zero hR hh.1 hP]
    intro α hα he
    have hl := (a.property (t ^ 2) (sq_pos_of_pos ht0) (pow_le_one₀ ht.1 ht.2) y hy).2 α hα
    rw [he, sub_self, norm_zero] at hl
    exact (not_lt.mpr hl) (by positivity)
  let cost (a : B) := (C : ℝ) * schwartzSeminormFamily d ([],[],s) a.val.1.val
  have hL' (a : B) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (c * t ^ 2) ^ q * (∫ y in t ^ 2 • K.val, ‖T a y‖ ∂m) ≤ cost a := by
    have ht0 := sq_pos_of_pos ht.1
    have ht1 := pow_le_one₀ ht.1.le ht.2 (n := 2)
    have he := a.property (t ^ 2) ht0 ht1
    apply hL a.val.1.val a.val.1.property a.val.2.val _ (mul_pos hc ht0)
      ((mul_le_of_le_one_left ht0.le hc1).trans ht1) _ (hK.smul (t ^ 2))
    · rintro _ ⟨y,hy,rfl⟩
      exact (he y hy).1
    · rintro _ ⟨y,hy,rfl⟩
      exact (he y hy).2
  have e (a : B) (w : List V) (y : V) : lineDerivWord w (T a) y =
      R.rhoCoverIteratedDerivative h P w (F a.val) (chart a.val.2.val y) :=
    (rhoCoverIteratedDerivative_mul_rhoCoverExp hR hh.1 hP _ _ _ _).symm
  suffices Controlled (fun i (a : B) => p i a.val) (fun a => ‖lineDerivWord w (T a) 0‖) by
    exact this.mono fun a => le_of_eq (by rw [e]; simp [H,chart,rhoCoverExp_zero hR hh.1 hP])
  refine estimate m (fun i (a : B) => hp i a.val) hK hi ho hd ht hc b q cost hL' ?_ w
  intro w'
  obtain ⟨l,u,hu,D,n,i,hr'⟩ := hr w' s
  choose g hg hg' he using fun a : B => hr' a.val.1.val a.val.1.property
  let g' (j : Fin l) (a : B) : B := ⟨(⟨g a j,hg a j⟩,a.val.2),a.property⟩
  refine ⟨l,u,hu,g',?_,?_⟩
  · intro j
    exact Controlled.mul (F := fun a : B => schwartzSeminormFamily d ([],[],s) (g a j))
      ⟨D,n,i,fun a => hg' a j⟩ C C.coe_nonneg
  · intro a y hy
    rw [e]
    refine (he a (chart a.val.2.val y) hy).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact (e (g' j a) (u j) y).symm

end Langlands.RealReductive
