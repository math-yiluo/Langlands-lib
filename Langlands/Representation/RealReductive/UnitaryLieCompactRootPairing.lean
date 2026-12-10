import Langlands.Analysis.SmoothIteratedFDerivSymm
import Langlands.Representation.RealReductive.UnitaryLieBoostWeightedCutoff
import Langlands.Representation.RealReductive.UnitaryLieChamberCutoffMoments
import Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde

/-!
# Differential pairing for the compact-root cutoff

On the angle space, pair the full and compact root products by
differentiating a scalar primitive of the dot product in its two
variables. Symmetry of the mixed derivative exchanges the two root
operators.
-/

open Langlands.Analysis MeasureTheory
open scoped BigOperators ContDiff

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

section MixedDerivatives

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

private theorem iteratedFDeriv_affine
    (f : H → ℂ) (hf : ContDiff ℝ ∞ f) (a : H) (L : E →L[ℝ] H) (x : E)
    {j : ℕ} (u : Fin j → E) :
    iteratedFDeriv ℝ j (fun y => f (a + L y)) x u =
      iteratedFDeriv ℝ j f (a + L x) (L ∘ u) := by
  have hg : ContDiff ℝ ∞ (fun z => f (a + z)) := hf.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ j ((fun z => f (a + z)) ∘ L) x u = _
  rw [L.iteratedFDeriv_comp_right hg x (by simp)]
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, ← iteratedFDeriv_comp_add_left]
  rfl

private theorem iteratedFDeriv_mixed_comm
    (f : E × H → ℂ) (hf : ContDiff ℝ ∞ f) (a : E) (b : H)
    {j k : ℕ} (u : Fin j → E) (v : Fin k → H) :
    iteratedFDeriv ℝ j
        (fun x => iteratedFDeriv ℝ k (fun y => f (x, y)) b v) a u =
      iteratedFDeriv ℝ k
        (fun y => iteratedFDeriv ℝ j (fun x => f (x, y)) a u) b v := by
  let L := ContinuousLinearMap.inl ℝ E H
  let M := ContinuousLinearMap.inr ℝ E H
  have hL (y : H) : iteratedFDeriv ℝ j (fun x => f (x, y)) a u =
      iteratedFDeriv ℝ j f (a, y) (L ∘ u) := by
    simpa [L] using iteratedFDeriv_affine f hf (0, y) L a u
  have hM (x : E) : iteratedFDeriv ℝ k (fun y => f (x, y)) b v =
      iteratedFDeriv ℝ k f (x, b) (M ∘ v) := by
    simpa [M] using iteratedFDeriv_affine f hf (x, 0) M b v
  have hdiff {m : ℕ} (w : Fin m → E × H) :
      ContDiff ℝ ∞ (fun z => iteratedFDeriv ℝ m f z w) :=
    (ContinuousMultilinearMap.apply ℝ _ _ w).contDiff.comp (hf.iteratedFDeriv_right (by simp))
  simp_rw [hL, hM]
  have hl := iteratedFDeriv_affine (fun z => iteratedFDeriv ℝ k f z (M ∘ v))
    (hdiff (M ∘ v)) (0, b) L a u
  have hr := iteratedFDeriv_affine (fun z => iteratedFDeriv ℝ j f z (L ∘ u))
    (hdiff (L ∘ u)) (a, 0) M b v
  rw [show (fun x => iteratedFDeriv ℝ k f (x, b) (M ∘ v)) =
    (fun x => iteratedFDeriv ℝ k f ((0, b) + L x) (M ∘ v)) by
      funext x; simp [L], hl]
  rw [show (fun y => iteratedFDeriv ℝ j f (a, y) (L ∘ u)) =
    (fun y => iteratedFDeriv ℝ j f ((a, 0) + M y) (L ∘ u)) by
      funext y; simp [M], hr]
  rw [show (0, b) + L a = (a, b) by simp [L], show (a, 0) + M b = (a, b) by simp [M],
    ← iteratedFDeriv_append_of_contDiffAt hf.contDiffAt (by simp),
    ← iteratedFDeriv_append_of_contDiffAt hf.contDiffAt (by simp)]
  exact iteratedFDeriv_append_comm_of_contDiffAt hf.contDiffAt (by simp) _ _

private theorem exists_iteratedDeriv_eq {P : ℝ → ℂ} (hP : ContDiff ℝ ∞ P) (k : ℕ) :
    ∃ Q : ℝ → ℂ, ContDiff ℝ ∞ Q ∧ iteratedDeriv k Q = P := by
  induction k with
  | zero => exact ⟨P, hP, iteratedDeriv_zero⟩
  | succ k ih =>
    obtain ⟨Q, hQ, hQk⟩ := ih
    let S (x : ℝ) : ℂ := ∫ t in 0..x, Q t
    have hS (x : ℝ) : HasDerivAt S (Q x) x :=
      intervalIntegral.integral_hasDerivAt_right (hQ.continuous.intervalIntegrable 0 x)
        (hQ.continuous.stronglyMeasurableAtFilter volume _) hQ.continuous.continuousAt
    have hD : deriv S = Q := funext fun x => (hS x).deriv
    refine ⟨S, contDiff_infty_iff_deriv.mpr ⟨fun x => (hS x).differentiableAt, hD ▸ hQ⟩, ?_⟩
    rwa [iteratedDeriv_succ', hD]

end MixedDerivatives

variable {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ)

local notation "Angles" => TorusAngles ι n
local notation "Roots" => ι × Fin n × Fin n
local notation "AllRoots" => collisionRoots ι n (0 : Angles)
local notation "CompactRoots" => unitaryLieCompactRoots (n := n) p
local notation "d" => unitaryLieCollisionDegree ι n
local notation "k" => Finset.card (unitaryLieCompactRoots (n := n) p)
local notation "r" => unitaryLieBoostCrossCard n p

private def angleDotLinear (x : Angles) : Angles →L[ℝ] ℝ :=
  ∑ a : ι × Fin n, x a • ContinuousLinearMap.proj a

private theorem angleDotLinear_apply (x y : Angles) : angleDotLinear x y = ∑ a, x a * y a := by
  simp [angleDotLinear, smul_eq_mul]

private theorem angleDotLinear_symm (x y : Angles) : angleDotLinear x y = angleDotLinear y x := by
  simp only [angleDotLinear_apply, mul_comm]

private theorem angleDotLinear_signature (θ : Angles) :
    angleDotLinear (unitaryLieConeTraceAngles p) θ =
      unitaryLieConeTrace p (torusAngleMap ι n θ) := by
  rw [angleDotLinear_apply, unitaryLieConeTrace_torusAngleMap, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < p i <;> simp [unitaryLieConeTraceAngles, hj]

variable [DecidableEq ι]

/-- The derivative in all positive compact root directions. -/
def unitaryLieCompactRootDerivative (F : Angles → ℂ) (θ : Angles) : ℂ :=
  iteratedFDeriv ℝ k F θ (fun j => rootDirection ι n ((CompactRoots).equivFin.symm j))

private theorem angleDotLinear_rootDirection (x : Angles) (a : Roots) :
    angleDotLinear x (rootDirection ι n a) = unitaryLieRootGap a x := by
  simp only [angleDotLinear_apply, rootDirection, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib,
    unitaryLieRootGap_apply]
  congr 1 <;> simp [Pi.single_apply, Finset.sum_ite_eq']

private theorem iteratedFDeriv_dot_comp_rootDirections
    (Q : ℝ → ℂ) (hQ : ContDiff ℝ ∞ Q) (x y : Angles) (s : Finset Roots) :
    iteratedFDeriv ℝ s.card (fun z => Q (angleDotLinear x z)) y
        (fun j => rootDirection ι n (s.equivFin.symm j)) =
      ((↑(∏ a ∈ s, unitaryLieRootGap a x) : ℂ)) * iteratedDeriv s.card Q (angleDotLinear x y) := by
  change iteratedFDeriv ℝ s.card (Q ∘ angleDotLinear x) y _ = _
  rw [(angleDotLinear x).iteratedFDeriv_comp_right hQ y (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  have hp := (s.equivFin.symm.prod_comp (fun a : s => unitaryLieRootGap a x)).trans
    (Finset.prod_coe_sort s (fun a => unitaryLieRootGap a x))
  simp only [angleDotLinear_rootDirection, hp, Complex.real_smul]

private theorem collisionDerivative_compactRootProduct_profile_eq_pairing
    (P : ℝ → ℂ) (hP : ContDiff ℝ ∞ P) :
    collisionDerivative ι n (0 : Angles)
        (fun x => (unitaryLieCompactRootProduct p x : ℂ) *
          P (unitaryLieConeTrace p (torusAngleMap ι n x))) 0 =
      unitaryLieCompactRootDerivative p
          (fun y => (↑(∏ a ∈ AllRoots, unitaryLieRootGap a y) : ℂ))
          (unitaryLieConeTraceAngles p) * iteratedDeriv r P 0 := by
  obtain ⟨Q, hQ, hQk⟩ := exists_iteratedDeriv_eq hP k
  let H (z : Angles × Angles) := Q (angleDotLinear z.1 z.2)
  have hH : ContDiff ℝ ∞ H := by
    apply hQ.comp
    simp only [angleDotLinear_apply]
    exact ContDiff.sum fun a _ => ((contDiff_apply ℝ _ a).comp contDiff_fst).mul
      ((contDiff_apply ℝ _ a).comp contDiff_snd)
  have hD : iteratedDeriv d Q = iteratedDeriv r P := by
    rw [← hQk, unitaryLieCollisionDegree_eq_card_compactRoots_add_cross p, add_comm]
    simp only [iteratedDeriv_eq_iterate, Function.iterate_add_apply]
  let s : Angles := unitaryLieConeTraceAngles p
  let v (i : Fin d) := rootDirection ι n ((AllRoots).equivFin.symm i)
  let u (i : Fin k) := rootDirection ι n ((CompactRoots).equivFin.symm i)
  have hy (x : Angles) :
      iteratedFDeriv ℝ k (fun y => H (x, y)) s u =
        (unitaryLieCompactRootProduct p x : ℂ) *
          P (unitaryLieConeTrace p (torusAngleMap ι n x)) := by
    change iteratedFDeriv ℝ k (fun y => Q (angleDotLinear x y)) s u = _
    rw [iteratedFDeriv_dot_comp_rootDirections Q hQ x s CompactRoots, hQk,
      angleDotLinear_symm x s, angleDotLinear_signature p]
    rfl
  have hx (y : Angles) :
      iteratedFDeriv ℝ d (fun x => H (x, y)) 0 v =
        (↑(∏ a ∈ AllRoots, unitaryLieRootGap a y) : ℂ) * iteratedDeriv r P 0 := by
    simp only [H, angleDotLinear_symm _ y]
    change iteratedFDeriv ℝ (Finset.card AllRoots) (fun x => Q (angleDotLinear y x)) 0
      (fun j => rootDirection ι n ((AllRoots).equivFin.symm j)) = _
    rw [iteratedFDeriv_dot_comp_rootDirections Q hQ y 0 AllRoots, map_zero]
    exact congrArg (_ * ·) (congrFun hD 0)
  have hm := iteratedFDeriv_mixed_comm H hH 0 s v u
  simp_rw [hx, hy] at hm
  have hprod : ContDiff ℝ ∞ (fun y : Angles => (↑(∏ a ∈ AllRoots, unitaryLieRootGap a y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_prod fun a _ => (unitaryLieRootGap a).contDiff)
  have hmul := iteratedFDeriv_smul_const_apply (A := ℂ) (v := iteratedDeriv r P 0)
    (hprod.contDiffAt (x := s).of_le (show (k : ℕ∞ω) ≤ ∞ by simp))
  simp only [smul_eq_mul] at hmul
  rw [hmul] at hm
  exact hm

open private iteratedFDeriv_mul_of_lower_eq_zero iteratedFDeriv_diagonal_eq_zero from
  Langlands.Representation.RealReductive.UnitaryCartan.Vandermonde

private theorem compactRootDerivative_fullProduct_signature :
    unitaryLieCompactRootDerivative p (fun y => (↑(∏ a ∈ AllRoots, unitaryLieRootGap a y) : ℂ))
        (unitaryLieConeTraceAngles p) =
      (2 : ℂ) ^ r * unitaryLieCompactRootDerivative p
        (fun y : Angles => (unitaryLieCompactRootProduct p y : ℂ)) 0 := by
  let s : Angles := unitaryLieConeTraceAngles p
  have hc (a : Roots) (ha : a ∈ CompactRoots) : unitaryLieRootGap a s = 0 := by
    have hsame := ((mem_unitaryLieCompactRoots p a).mp ha).2
    by_cases h : a.2.1.val < p a.1
    · simp [s, unitaryLieConeTraceAngles, h, hsame.mp h]
    · have h' : ¬ a.2.2.val < p a.1 := fun ha => h (hsame.mpr ha)
      simp [s, unitaryLieConeTraceAngles, h, h']
  have hcross (a : Roots) (ha : a ∈ unitaryLieCrossRoots p) : unitaryLieRootGap a s = 2 := by
    obtain ⟨hpos, hneg⟩ := (mem_unitaryLieCrossRoots p a).mp ha
    norm_num [s, unitaryLieConeTraceAngles, hpos, not_lt.mpr hneg]
  let C (x : Angles) := (unitaryLieCompactRootProduct p x : ℂ)
  let B (x : Angles) := (↑(∏ a ∈ unitaryLieCrossRoots (n := n) p,
    (2 + unitaryLieRootGap a x)) : ℂ)
  have hshift :
      (fun x : Angles => (↑(∏ a ∈ AllRoots, unitaryLieRootGap a (s + x)) : ℂ)) =
        fun x => C x * B x := by
    funext x
    rw [rootGapProduct_eq_compact_mul_cross p, Complex.ofReal_mul]
    congr 1
    · unfold C unitaryLieCompactRootProduct
      congr 1
      exact Finset.prod_congr rfl fun a ha => by rw [map_add, hc a ha, zero_add]
    · unfold B
      congr 1
      exact Finset.prod_congr rfl fun a ha => by rw [map_add, hcross a ha]
  have hC : ContDiff ℝ ∞ C :=
    Complex.ofRealCLM.contDiff.comp (contDiff_unitaryLieCompactRootProduct (n := n) p)
  have hB : ContDiff ℝ ∞ B :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_prod fun a _ => contDiff_const.add (unitaryLieRootGap a).contDiff)
  have hB0 : B 0 = (2 : ℂ) ^ r := by
    simp [B, card_unitaryLieCrossRoots]
  let T : Angles [×k]→L[ℝ] ℂ :=
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin k) ℂ).compContinuousLinearMap
      (fun j => Complex.ofRealCLM.comp (unitaryLieRootGap ((CompactRoots).equivFin.symm j)))
  have hCeq : C = fun x => T (fun _ => x) := by
    funext x
    unfold C unitaryLieCompactRootProduct
    rw [Complex.ofReal_prod]
    simp only [T, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    rw [(CompactRoots).equivFin.symm.prod_comp (fun a : CompactRoots => (unitaryLieRootGap a x : ℂ))]
    exact (Finset.prod_coe_sort CompactRoots (fun a => (unitaryLieRootGap a x : ℂ))).symm
  have hzero (j : ℕ) (hj : j < k) : iteratedFDeriv ℝ j C 0 = 0 := by
    rw [hCeq]
    exact iteratedFDeriv_diagonal_eq_zero T hj
  unfold unitaryLieCompactRootDerivative
  rw [← show iteratedFDeriv ℝ k
      (fun x : Angles => (↑(∏ a ∈ AllRoots, unitaryLieRootGap a (s + x)) : ℂ)) 0 =
      iteratedFDeriv ℝ k (fun y => (↑(∏ a ∈ AllRoots, unitaryLieRootGap a y) : ℂ))
        (unitaryLieConeTraceAngles p) by
          simpa only [add_zero] using iteratedFDeriv_comp_add_left (𝕜 := ℝ)
            (f := fun y : Angles => (↑(∏ a ∈ AllRoots, unitaryLieRootGap a y) : ℂ)) k s 0,
    hshift, iteratedFDeriv_mul_of_lower_eq_zero hC.contDiffAt hB.contDiffAt hzero, hB0]
  exact mul_comm _ _

/-- The full collision derivative of a compact-root product times a
cone-trace profile uses precisely one scalar derivative per cross-root
direction. -/
theorem collisionDerivative_compactRootProduct_profile
    (P : ℝ → ℂ) (hP : ContDiff ℝ ∞ P) :
    collisionDerivative ι n (0 : Angles)
        (fun x => (unitaryLieCompactRootProduct p x : ℂ) *
          P (unitaryLieConeTrace p (torusAngleMap ι n x))) 0 =
      (2 : ℂ) ^ r * unitaryLieCompactRootDerivative p
        (fun x : Angles => (unitaryLieCompactRootProduct p x : ℂ)) 0 * iteratedDeriv r P 0 := by
  rw [collisionDerivative_compactRootProduct_profile_eq_pairing p P hP,
    compactRootDerivative_fullProduct_signature p]

end

end Langlands.RealReductive
