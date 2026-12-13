import Langlands.Representation.RealReductive.PolarConjugationGrowth
import Langlands.Representation.RealReductive.CompactCentralizerLengthProof
import Langlands.Representation.RealReductive.CartanLengthMulComparison
import Langlands.Representation.RealReductive.EllipticCompactDiscriminant

/-! # A length comparison with a loss in the elliptic discriminant -/

noncomputable section
set_option autoImplicit false
open Langlands.LinearLieGroup Langlands.Shimura NormedSpace
namespace Langlands.RealReductive

universe u v

private theorem rise {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 < t → 0 ≤ g t) (y : ℝ) (hy : 0 < y) : f 0 ≤ f y := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f g hy hc.continuousOn (fun s _ => hd s)
  have h := hg t ht.1
  rw [he, le_div_iff₀ (sub_pos.mpr hy), zero_mul, sub_nonneg] at h
  exact h

private theorem symmetric_rise {f g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hg : ∀ t, 0 < t → g (-t) ≤ g t) (y : ℝ) (hy : 0 < y) : 2 * f 0 ≤ f y + f (-y) := by
  have h (t : ℝ) : HasDerivAt (fun s => f s + f (-s)) (g t - g (-t)) t := by
    simpa [sub_eq_add_neg] using! (hd t).add (((hd (-t)).comp t (hasDerivAt_id' t).neg))
  simpa only [neg_zero, two_mul] using rise h (fun t ht => sub_nonneg.mpr (hg t ht)) y hy

open private hasDerivAt_polarTrace hasDerivAt_polarSpeed polarSpeed_mono from
  Langlands.Representation.RealReductive.PolarConjugationGrowth

section
variable {A : Type u} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [FiniteDimensional ℝ A] (σ : AlgebraInvolution ℝ A)
local notation "Q" => involutionTraceForm σ
local notation "C" => polarConjugate

private theorem polar_trace_growth (hσ : σ.IsPositive) {X : A} (hX : σ X = X) (a : A) :
    2 * Q a a + 4 * Q (X * a - a * X) (X * a - a * X) ≤
      Q (C X a 1) (C X a 1) + Q (C X a (-1)) (C X a (-1)) := by
  let d := X * a - a * X
  let D (t : ℝ) := Q (C X d t) (C X d t)
  have hb (t : ℝ) (ht : 0 < t) : 2 * Q d d ≤ D t + D (-t) := by
    have h := symmetric_rise (hasDerivAt_polarTrace σ X d) (fun s hs =>
      polarSpeed_mono σ hσ hX d (by linarith : -s ≤ s)) t ht
    simpa only [D, polarConjugate, zero_smul, exp_zero, one_mul, mul_one] using h
  have he (t : ℝ) : X * C X a t - C X a t * X = C X d t := by
    have h1 : Commute X (exp (t • X)) := ((Commute.refl X).smul_right t).exp_right
    have h2 : Commute (exp (t • -X)) X := ((Commute.refl X).neg_left.smul_left t).exp_left
    simp only [polarConjugate, d, mul_sub, sub_mul, mul_assoc, h2.eq]
    rw [← mul_assoc, h1.eq, mul_assoc]
  let p := polarConjugateSpeed σ X a
  have hp (t : ℝ) : HasDerivAt p (4 * D t) t := by
    simpa only [he] using hasDerivAt_polarSpeed σ hX a t
  have hm (t : ℝ) : HasDerivAt (fun s => p s - p (-s) - 8 * Q d d * s)
      (4 * D t + 4 * D (-t) - 8 * Q d d) t := by
    simpa using! ((hp t).sub ((hp (-t)).comp t (hasDerivAt_id' t).neg)).sub
      ((hasDerivAt_id' t).const_mul (8 * Q d d))
  have hq (t : ℝ) : HasDerivAt (fun s => Q (C X a s) (C X a s) - 2 * Q d d * s ^ 2)
      (p t - 4 * Q d d * t) t := by
    convert (hasDerivAt_polarTrace σ X a t).sub
      (((hasDerivAt_id' t).pow 2).const_mul (2 * Q d d)) using 1
    dsimp [p]
    ring
  have h := symmetric_rise hq (fun t ht => by
    have hr := rise hm (fun s hs => by linarith [hb s hs]) t ht
    simp only [neg_zero] at hr
    linarith) 1 zero_lt_one
  simp only [d, polarConjugate, zero_smul, exp_zero, one_mul, mul_one] at h ⊢
  linarith
end

namespace RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

open private traceSize height continuous_height height_growth log_height_bound
  polar_pow polar_smul trace_nonneg from Langlands.Representation.RealReductive.CompactCentralizerLengthProof
open private dagger_exp_toUnits from Langlands.Representation.RealReductive.CartanDecompositionProof

local notation "β" => involutionTraceForm R.dagger
local notation "U" => (fun g : G => (R.toUnits g : A))
local notation "V" => R.zeroPolarSpace
local notation "L" => (fun X : V => R.cartanLength (R.exp X))
local notation "T" => (fun k : R.maximalCompact => 1 - R.zeroPolarAdjoint k⁻¹)

private theorem traceSize_cartan (g : G) : traceSize R (R.cartan g) = traceSize R g⁻¹ := by
  have hc : U (R.cartan g) = R.dagger (U g⁻¹) := by
    simp only [toUnits_cartan, cartanUnits_val, map_inv]
  unfold traceSize
  rw [hc, ParabolicPair.involutionTraceForm_dagger R, R.dagger.apply_apply]

private theorem polar_displacement_trace (k : R.maximalCompact) (X : V) :
    β (T k X : A) (T k X : A) =
      β ((X : A) * U k - U k * (X : A)) ((X : A) * U k - U k * (X : A)) := by
  have he : U k * (T k X : A) = U k * (X : A) - (X : A) * U k := by
    change U k * (((X : R.lieAlgebra) - R.adjoint (k : G)⁻¹ X : R.lieAlgebra) : A) = _
    rw [AddSubgroupClass.coe_sub, R.coe_adjoint_apply, map_inv, inv_inv, mul_sub,
      ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hu := (R.mem_maximalCompact_iff_dagger_mul_self _).mp k.2
  rw [← neg_sub, map_neg, map_neg, LinearMap.neg_apply, neg_neg, ← he,
    involutionTraceForm_mul_left, ← mul_assoc, hu, one_mul]

set_option maxHeartbeats 600000 in
private theorem height_ge_polar_displacement (k : R.maximalCompact) (X : V) :
    β (T k X : A) (T k X : A) ≤ height R (R.exp X * (k : G) * (R.exp X)⁻¹) := by
  have h := polar_trace_growth R.dagger R.dagger_isPositive (R.mem_pSpace.mp X.2.1) (U k)
  rw [← R.polar_displacement_trace] at h
  have hc : R.cartan (R.exp X) = (R.exp X)⁻¹ := by
    apply R.toUnits_injective
    rw [R.toUnits_cartan, map_inv]
    change (R.dagger.units (R.toUnits (R.exp X)))⁻¹ = _
    rw [dagger_exp_toUnits R (⟨X, X.2.1⟩ : R.pSpace)]
  have hk := (R.mem_maximalCompact _).mp k.2
  have h1 : polarConjugate (X : A) (U k) 1 = U (R.exp X * (k : G) * (R.exp X)⁻¹) := by
    rw [← R.exp_neg]
    simp only [polarConjugate, one_smul, map_mul, Units.val_mul, R.coe_toUnits_exp,
      NegMemClass.coe_neg]
  have h2 : polarConjugate (X : A) (U k) (-1) = U (R.cartan (R.exp X * (k : G) * (R.exp X)⁻¹)) := by
    rw [map_mul, map_mul, map_inv, hk, hc, inv_inv, ← R.exp_neg]
    simp only [polarConjugate, neg_smul, one_smul, neg_neg, map_mul, Units.val_mul,
      R.coe_toUnits_exp, NegMemClass.coe_neg]
  rw [h1, h2] at h
  unfold height
  rw [← traceSize_cartan]
  unfold traceSize
  linarith [trace_nonneg R (T k X : A), trace_nonneg R (U k)]

private theorem adjugate_bound {S E : Type*} [TopologicalSpace S] [CompactSpace S]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : S → Module.End ℝ E) (hF : ∀ X, Continuous fun k => F k X)
    (f : E → ℝ) (hf : Continuous f) (r : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ k X, ‖F k X‖ ≤ r → f ((F k).det • X) ≤ B := by
  let := FiniteDimensional.proper ℝ E
  let b := Module.finBasis ℝ E
  let M := fun k => LinearMap.toMatrix b b (F k)
  have hM : Continuous M := by
    refine continuous_matrix fun i j => ?_
    simp only [M, LinearMap.toMatrix_apply]
    exact (b.coord i).continuous_of_finiteDimensional.comp (hF (b j))
  let A := fun k => Matrix.toLin b b (M k).adjugate
  have hA : Continuous (fun p : S × E => A p.1 p.2) := by
    simp only [A, Matrix.toLin_apply]
    apply continuous_finsetSum
    intro j _
    apply Continuous.smul _ continuous_const
    exact (continuous_apply j).comp ((hM.matrix_adjugate.comp continuous_fst).matrix_mulVec
      (continuous_pi fun i => (b.coord i).continuous_of_finiteDimensional.comp continuous_snd))
  have hAX (k : S) (X : E) : A k (F k X) = (F k).det • X := by
    have he := congrArg (Matrix.toLin b b) (Matrix.adjugate_mul (M k))
    rw [Matrix.toLin_mul b b b, map_smul, Matrix.toLin_one] at he
    simp only [M, Matrix.toLin_toMatrix, LinearMap.det_toMatrix] at he
    exact LinearMap.congr_fun he X
  obtain ⟨B,hB⟩ := (isCompact_univ.prod (isCompact_closedBall (0 : E) r)).bddAbove_image
    (hf.comp hA).continuousOn
  refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left ..), fun k X hX => ?_⟩
  rw [← hAX]
  exact (hB ⟨(k, F k X), ⟨Set.mem_univ _, by simpa [Metric.mem_closedBall] using hX⟩, rfl⟩).trans
    (le_max_right ..)

private theorem length_smul (t : ℝ) (X : V) : L (t • X) = |t| * L X := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact polar_smul R t ht ⟨X, X.2.1⟩
  rw [abs_of_nonpos ht]
  have he : L ((-t) • X) = -t * L X := polar_smul R _ (neg_nonneg.mpr ht) ⟨X, X.2.1⟩
  rw [← he, show (-t) • X = -(t • X) from neg_smul t X]
  simp only [NegMemClass.coe_neg, R.exp_neg, R.cartanLength_inv]

private theorem det_step_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : R.maximalCompact) (X : V),
      height R (R.exp X * (k : G) * (R.exp X)⁻¹) ≤ 2 * height R k →
        |R.zeroPolarDet k⁻¹| * L X ≤ B := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let := FiniteDimensional.proper ℝ V
  let e : V →L[ℝ] R.pSpace := (Submodule.inclusion (inf_le_left : V ≤ R.pSpace)).toContinuousLinearMap
  obtain ⟨C,hC,h⟩ := R.exists_norm_le_mul_cartanLength_exp e
    (fun _ _ he => Subtype.ext (congrArg (fun x : R.pSpace => (x : R.lieAlgebra)) he))
  obtain ⟨M,hM⟩ := R.isCompact_maximalCompact.bddAbove_image (continuous_height R).continuousOn
  have hT (X : V) : Continuous fun k => T k X :=
    continuous_const.sub ((R.continuous_zeroPolarAdjoint_apply X).comp continuous_inv)
  have hL : Continuous L := R.continuous_cartanLength_of_traceForm.comp
    (R.continuous_exp.comp continuous_subtype_val)
  obtain ⟨B,hB,hb⟩ := adjugate_bound T hT L hL (C * Real.sqrt M)
  refine ⟨B,hB,fun k X hX => ?_⟩
  rw [← length_smul]
  apply hb k X
  apply (h _).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  rw [R.cartanLength_exp_eq_sqrt_traceForm]
  apply Real.sqrt_le_sqrt
  change β (T k X : A) (T k X : A) / 2 ≤ M
  have hm : height R k ≤ M := hM ⟨k, k.2, rfl⟩
  linarith [R.height_ge_polar_displacement k X]

private theorem small_height_step :
    ∃ B : ℝ, 0 < B ∧ ∀ (k : R.maximalCompact) (X : V),
      |R.zeroPolarDet k⁻¹| * L X ≤ B * (1 + R.cartanLength (R.exp X * (k : G) * (R.exp X)⁻¹)) := by
  obtain ⟨D, hD, h⟩ := log_height_bound R
  obtain ⟨C, hC, hstep⟩ := R.det_step_bound
  have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  refine ⟨C * (D / Real.log 2 + 1), by positivity, fun k X => ?_⟩
  let g := R.exp X * (k : G) * (R.exp X)⁻¹
  let r := D / Real.log 2 * (1 + R.cartanLength g)
  let n := ⌊r⌋₊ + 1
  have hn : (0 : ℝ) < n := by unfold n; positivity
  have hg := R.cartanLength_nonneg g
  have hn₁ : r < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one r
  have hn₂ : (n : ℝ) ≤ (D / Real.log 2 + 1) * (1 + R.cartanLength g) := by
    have hr : 0 ≤ r := by unfold r; positivity
    simp only [n, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add (Nat.floor_le hr) (le_add_of_nonneg_right hg)
  let Y : V := (n : ℝ)⁻¹ • X
  have hs : height R (R.exp Y * (k : G) * (R.exp Y)⁻¹) ≤ 2 * height R k := by
    by_contra! hbig
    let Z : R.pSpace := ⟨-(Y : R.lieAlgebra), R.pSpace.neg_mem Y.2.1⟩
    have he : R.exp (Z : R.lieAlgebra) = (R.exp Y)⁻¹ := R.exp_neg _
    have hz : (R.exp (Z : R.lieAlgebra)) ^ n = (R.exp X)⁻¹ := by
      rw [polar_pow, ← R.exp_neg]
      have hy : (n : ℝ) • Y = X := smul_inv_smul₀ hn.ne' X
      change R.exp ((n : ℝ) • -(Y : R.lieAlgebra)) = _
      rw [smul_neg, ← SetLike.val_smul, hy]
    have hbig' : 2 * height R k <
        height R ((R.exp (Z : R.lieAlgebra))⁻¹ * (k : G) * R.exp Z) := by
      rwa [he, inv_inv]
    have hpow : 2 ^ n ≤ height R g := by
      have hp := height_growth R _ _ (dagger_exp_toUnits R Z) one_lt_two hbig' n
      rwa [hz, inv_inv] at hp
    have hlog := (Real.log_le_log (by positivity) hpow).trans (h g)
    rw [Real.log_pow] at hlog
    apply hn₁.not_ge
    rw [show r = D * (1 + R.cartanLength g) / Real.log 2 from div_mul_eq_mul_div ..,
      le_div_iff₀ hl]
    exact hlog
  have ht := hstep k Y hs
  rw [R.length_smul (n : ℝ)⁻¹ X, abs_of_pos (inv_pos.mpr hn), mul_left_comm, inv_mul_le_iff₀ hn, mul_comm (n : ℝ)] at ht
  rw [mul_assoc C]
  exact ht.trans (mul_le_mul_of_nonneg_left hn₂ hC.le)

private theorem length_conj_compact (u : R.maximalCompact) (g : G) :
    R.cartanLength ((u : G) * g * (u : G)⁻¹) = R.cartanLength g := by
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨k, Z⟩, heq⟩ := e.surjective g
  rw [he, R.cartanMap_apply] at heq
  rw [← heq, ← mul_assoc]
  exact (R.cartanLength_mul_exp_mul (u * k) u⁻¹ Z).trans (by
    simpa using (R.cartanLength_mul_exp_mul k 1 Z).symm)

private theorem length_conj_zeroGroup :
    ∃ B : ℝ, 0 < B ∧ ∀ (x : R.zeroGroup) (k : R.maximalCompact),
      |R.zeroPolarDet k⁻¹| * R.cartanLength (x : G) ≤
        B * (1 + R.cartanLength ((x : G)⁻¹ * (k : G) * (x : G))) := by
  obtain ⟨B,hB,h⟩ := R.small_height_step
  refine ⟨B,hB,fun x k => ?_⟩
  obtain ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨⟨u, Z⟩, heq⟩ := e.surjective (x : G)⁻¹
  rw [he, R.cartanMap_apply] at heq
  have hz : (Z : R.lieAlgebra) ∈ R.lieZeroGroup := by
    rw [R.mem_lieZeroGroup_iff_exp, show R.exp Z = (u : G)⁻¹ * (x : G)⁻¹ by
      rw [← heq, inv_mul_cancel_left]]
    exact R.zeroGroup.mul_mem (R.zeroGroup.inv_mem (R.maximalCompact_le_zeroGroup u.2))
      (R.zeroGroup.inv_mem x.2)
  have hx : R.cartanLength (x : G) = R.cartanLength (R.exp Z) := by
    rw [← R.cartanLength_inv, ← heq]
    simpa using R.cartanLength_mul_exp_mul u 1 Z
  have hxk : (x : G)⁻¹ * (k : G) * (x : G) =
      (u : G) * (R.exp Z * (k : G) * (R.exp Z)⁻¹) * (u : G)⁻¹ := by
    rw [show (x : G) = ((u : G) * R.exp Z)⁻¹ by rw [heq, inv_inv]]
    group
  rw [hx, hxk, R.length_conj_compact]
  exact h k ⟨Z,Z.2,hz⟩

/-- The length of an elliptic conjugate controls the conjugator up to one power
of the absolute Weyl discriminant. -/
theorem exists_elliptic_length_le {h : LieSubalgebra ℝ R.lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) :
    ∃ C : ℝ, 0 < C ∧ ∃ q : ℕ, ∀ (x : R.zeroGroup) (t : R.cartanSubgroup h),
      |R.weylDiscriminant (t : G)| ^ q * (1 + R.cartanLength (x : G)) ≤
        C * (1 + R.cartanLength ((x : G)⁻¹ * (t : G) * (x : G))) := by
  let : CompactSpace (R.cartanSubgroup h) := isCompact_iff_compactSpace.mp
    (isCompact_cartanSubgroup_of_isEllipticCartan (connectedRealPointsInnerType A G R hR) hh)
  let D := R.ellipticCompactDenominator hR hh
  let e := R.ellipticToK hR hh
  have hD : Continuous D := (R.isExpLieAlgebra_compactUnits.continuous_weylDenominator
    (R.isAbelianLieSubgroup_ellipticRange hR hh)).comp (R.ellipticRangeEquiv hR hh).continuous
  have hP : Continuous (fun t => R.zeroPolarDet (e t)⁻¹) :=
    R.continuous_zeroPolarDet.comp (R.continuous_ellipticToK hR hh).inv
  obtain ⟨M,hM⟩ := isCompact_univ.bddAbove_image (hD.abs.add hP.abs).continuousOn
  obtain ⟨B,hB,h⟩ := R.length_conj_zeroGroup
  let N := max 1 M
  have hN : 0 < N := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨N * (N + B), by positivity, 1, fun x t => ?_⟩
  rw [pow_one, R.weylDiscriminant_eq_ellipticCompactDenominator_mul hR hh, abs_mul, mul_assoc,
    mul_assoc N]
  have hm : |D t| + |R.zeroPolarDet (e t)⁻¹| ≤ N :=
    (hM ⟨t, Set.mem_univ _, rfl⟩).trans (le_max_right ..)
  have hd : |D t| ≤ N := (le_add_of_nonneg_right (abs_nonneg _)).trans hm
  have hp : |R.zeroPolarDet (e t)⁻¹| ≤ N := (le_add_of_nonneg_left (abs_nonneg _)).trans hm
  apply mul_le_mul hd _ (mul_nonneg (abs_nonneg _) (by linarith [R.cartanLength_nonneg (x : G)])) hN.le
  rw [mul_add, mul_one, add_mul]
  apply add_le_add _ (h x (e t))
  exact hp.trans (le_mul_of_one_le_right hN.le (le_add_of_nonneg_right (R.cartanLength_nonneg _)))

end RealReductiveGroup
end Langlands.RealReductive
