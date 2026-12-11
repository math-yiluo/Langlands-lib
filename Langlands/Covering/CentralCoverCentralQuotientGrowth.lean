import Langlands.Automorphic.CentralQuotientGrowthCoordinates
import Langlands.Covering.CentralCoverSmoothLevelAction
import Langlands.Covering.CentralCoverCompactCoordinateEstimate
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting

/-! # Growth from the norm-one fibre of a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold NNReal

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold
open Langlands.Algebra.SignedCartanCasimir RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L)
  {d N : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N))

local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "V" => coverSmoothLevel π L
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "act" => coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL

include hπ in
private theorem exists_coverRealOneParameterLift (c : ℝ → AdelicGroupPoints F G)
    (hc : Continuous c) (h0 : c 0 = 1) (ha : ∀ t u, c (t + u) = c t * c u) :
    ∃ b : ℝ → E, Continuous b ∧ b 0 = 1 ∧ (∀ t, π (b t) = c t) ∧
      ∀ t u, b (t + u) = b t * b u := by
  obtain ⟨b, ⟨hb0, hb⟩, _⟩ :=
    hπ.isCoveringMap.existsUnique_continuousMap_lifts ⟨c, hc⟩ 0 1 (by simpa using h0.symm)
  have hproj (t : ℝ) : π (b t) = c t := congrFun hb t
  refine ⟨b, b.continuous, hb0, hproj, fun t => ?_⟩
  have he : (fun s : ℝ => b (t + s)) = fun s => b t * b s := by
    refine hπ.isCoveringMap.eq_of_comp_eq
      (b.continuous.comp (continuous_const.add continuous_id))
      (continuous_const.mul b.continuous) ?_ 0 ?_
    · funext s
      simp only [Function.comp_apply, map_mul, hproj, ha]
    · simp [hb0]
  exact congrFun he

/-- Values of finitely many central derivatives on the lifted norm-one fibre
control the whole fixed-level function by a polynomial of uniform degree. -/
def CoverCentralQuotientGrowthStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  0 < N → IsConnectedReductive G → IsClosedSubgroup rho →
  ∀ (J : Ideal Z), Module.Finite ℂ (Z ⧸ J.restrictScalars ℂ) →
    ∃ (m : ℕ) (z : Fin m → Z) (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ f : V, (∀ w ∈ J, act w.val f = 0) →
      ∀ s : ℝ, 0 ≤ s →
        (∀ i n, π n ∈ normOneSubgroup F G → ‖(act (z i).val f).val n‖ ≤ s) →
        ∀ x, ‖f.val x‖ ≤ C * adelicHeight F G rho (π x) ^ k * s

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem coverCentralQuotientGrowth : CoverCentralQuotientGrowthStatement hπ hL hsmooth hcalc rho := by
  intro hN hG hρ J hJ
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let W := smoothModel F d
  let I := 𝓘(ℝ, W)
  let : LieGroup I (minSmoothness ℝ 3) Ai := LieGroup.of_le (n := ∞) (by simp)
  let Q := Z ⧸ J
  let q : Z →ₐ[ℂ] Q := Ideal.Quotient.mkₐ ℂ J
  let : Module.Finite ℂ Q := hJ
  let : Module.Free ℂ Q := Module.Free.of_divisionRing ℂ Q
  let m := Module.finrank ℂ Q
  let basis : Module.Basis (Fin m) ℂ Q := Module.finBasis ℂ Q
  choose z hz using fun i => Ideal.Quotient.mk_surjective (basis i)
  have hzq (i : Fin m) : q (z i) = basis i := hz i
  let T := Fin m → ℂ
  obtain ⟨r, c, hc, hc₀, hcadd, hccent, cp, kp, hcp, hsplit⟩ :=
    PositiveRealTorus.centralLogParameter F G rho hsmooth hG hρ hN
  let P := ULift.{u} (Fin r) → ℝ
  let Iₚ := 𝓘(ℝ, P)
  let ray (x : P) (t : ℝ) := c (t • x)
  have hray (x : P) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (ray x) :=
    hc.comp ((ContinuousLinearMap.toSpanSingleton ℝ x).contDiff.contMDiff)
  have hray₀ (x : P) : ray x 0 = 1 := by simp [ray, hc₀]
  have hrayAdd (x : P) (s t : ℝ) : ray x (s + t) = ray x s * ray x t := by
    change c ((s + t) • x) = c (s • x) * c (t • x)
    rw [add_smul, hcadd]
  let X : P →L[ℝ] W := mfderiv Iₚ I c 0
  have hX (x : P) : mfderiv 𝓘(ℝ, ℝ) I (ray x) 0 (1 : ℝ) = X x := by
    let M := ContinuousLinearMap.toSpanSingleton ℝ x
    change mfderiv 𝓘(ℝ, ℝ) I (c ∘ M) 0 (1 : ℝ) = _
    have hM : MDifferentiableAt 𝓘(ℝ, ℝ) Iₚ M 0 :=
      (M.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    rw [mfderiv_comp 0 (hc.mdifferentiableAt (by simp)) hM, mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    change (mfderiv Iₚ I c (M 0) : P →L[ℝ] W) (M 1) = X x
    rw [map_zero, ContinuousLinearMap.toSpanSingleton_apply_one]
    rfl
  let gen : P →ₗ[ℝ] U := (realGenerator (L := GroupLieAlgebra I Ai)).toLinearMap.comp X.toLinearMap
  have hgen (x : P) : gen x ∈ Z := by
    have h := centralCurveEnveloping F G hsmooth hG (ray x) (hray x) (hray₀ x)
      (fun t y => hccent (t • x) y)
    change realGenerator (L := GroupLieAlgebra I Ai) (mfderiv 𝓘(ℝ, ℝ) I (ray x) 0 (1 : ℝ)) ∈ Z at h
    rw [hX] at h
    exact h
  let ξ : P →ₗ[ℝ] Z := gen.codRestrict ((Z).toSubmodule.restrictScalars ℝ) hgen
  let : NormedSpace ℝ (T →L[ℂ] T) := NormedSpace.restrictScalars ℝ ℂ _
  let B₀ : Z →ₗ[ℂ] T →L[ℂ] T := LinearMap.toContinuousLinearMap.toLinearMap.comp
    ((basisMultiplication basis).comp q.toLinearMap)
  let B : P →L[ℝ] T →L[ℂ] T := ((B₀.restrictScalars ℝ).comp ξ).toContinuousLinearMap
  let a := ⌈‖B‖⌉₊
  let R := (basisEval basis (1 : Q)).toContinuousLinearMap
  refine ⟨m, z, (1 + ‖R‖) * cp ^ a, kp * a, mul_pos (by positivity) (pow_pos hcp _), ?_⟩
  intro f hf s hs hvals g
  let D := (act).comp (Subalgebra.center ℂ U).val
  let orbit : Z →ₗ[ℂ] V :=
    { toFun := fun w => D w f
      map_add' := fun w v => by rw [map_add, LinearMap.add_apply]
      map_smul' := fun a w => by rw [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let actQ : Q →ₗ[ℂ] V := (J.restrictScalars ℂ).liftQ orbit
    (fun w hw => LinearMap.mem_ker.mpr (hf w hw))
  have hactQ (w : Z) : actQ (q w) = D w f := rfl
  have hactQ_mul (w : Z) (v : Q) : actQ (q w * v) = D w (actQ v) := by
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    change actQ (q w * q v) = D w (actQ (q v))
    rw [← map_mul, hactQ, hactQ, map_mul, Module.End.mul_apply]
  let eval (a : E) : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => v.val a
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let ψ (a : E) := (eval a).comp actQ
  obtain ⟨x, n, hg, hx⟩ := hsplit (π g)
  obtain ⟨lift, hLift, hLift₀, hLiftπ, hLiftAdd⟩ :=
    exists_coverRealOneParameterLift hπ (fun t => ofInfinite F G (ray x t))
      ((ofInfinite F G).continuous.comp (hray x).continuous)
      (by rw [hray₀, map_one]) (fun s t => by rw [hrayAdd, map_mul])
  let g₀ := g * (lift 1)⁻¹
  have hg₀ : π g₀ = n.val := by
    change π (g * (lift 1)⁻¹) = n.val
    rw [map_mul, map_inv, hLiftπ, hg, show ray x 1 = c x by simp [ray], mul_inv_cancel_right]
  let path (t : ℝ) := g₀ * lift t
  let Φ (t : ℝ) : T := fun i => ψ (path t) (basis i)
  have hΦ (t : ℝ) : HasDerivAt Φ (B x (Φ t)) t := by
    apply hasDerivAt_pi.mpr
    intro i
    let f' := actQ (basis i)
    let hf' := isSmoothFunction_of_coverSmoothLevel hL f'
    obtain ⟨u, hu⟩ := hf'.2.1 (path t)
    have huSmooth := (isPlotSmooth_iff_contMDiff F G hsmooth _).mp u.property
    have hd := hasDerivAt_mul_smoothOneParameter (ray x) (hray x) (hray₀ x) (hrayAdd x)
      u.val huSmooth 1 0
    rw [hX, hray₀, mul_one] at hd
    have he : (fun ε => Φ (t + ε) i) =ᶠ[𝓝 (0 : ℝ)] fun ε => u.val (1 * ray x ε) := by
      have ht : Tendsto lift (𝓝 (0 : ℝ)) (𝓝 1) := hLift.tendsto' 0 1 hLift₀
      filter_upwards [ht hu] with ε hε
      change f'.val (g₀ * lift (t + ε)) = u.val (1 * ray x ε)
      rw [hLiftAdd, ← mul_assoc, one_mul]
      exact hε _ (hLiftπ ε)
    have hODE : B x (Φ t) i = ψ (path t) (q (ξ x) * basis i) := by
      change basisEval basis (q (ξ x) * basis i) (fun j => ψ (path t) (basis j)) = _
      exact basisEval_values basis _ _
    have hRhs : B x (Φ t) i = groupDirectionalValue I (X x) u.val 1 := by
      rw [hODE]
      change (actQ (q (ξ x) * basis i)).val (path t) = _
      rw [hactQ_mul]
      change (act (coverDirectionalEnveloping hsmooth (X x)) f').val (path t) = _
      rw [coverSmoothLevelEnvelopingAction_apply, coverEnvelopingValue_of_slice hcalc hπ hf' _ hu,
        coverDirectionalEnveloping, plotSmoothEnvelopingAction_real_generator, plotSmoothDifferential_apply]
      rfl
    rw [hRhs]
    have hd₀ := hd.congr_of_eventuallyEq he
    have hd₁ := hd₀.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
    rw [one_smul] at hd₁
    have heq (r : ℝ) : t + (r - t) = r := by ring
    simpa only [Function.comp_def, id_eq, heq] using hd₁
  have hΦ₀ : ‖Φ 0‖ ≤ s := by
    apply (pi_norm_le_iff_of_nonneg hs).mpr
    intro i
    change ‖(actQ (basis i)).val (path 0)‖ ≤ s
    have hp₀ : path 0 = g₀ := by change g₀ * lift 0 = _; rw [hLift₀, mul_one]
    rw [hp₀, ← hzq i, hactQ]
    exact hvals i g₀ (by rw [hg₀]; exact n.property)
  have hΦ₁ := norm_one_le_of_linearODE (B x) Φ hΦ s hΦ₀
  have hp₁ : path 1 = g := inv_mul_cancel_right _ _
  have heval : f.val g = R (Φ 1) := by
    change eval g f = basisEval basis (1 : Q) (fun i => ψ (path 1) (basis i))
    rw [basisEval_values, hp₁]
    change eval g f = eval g (actQ 1)
    rw [← map_one q, hactQ, map_one, Module.End.one_apply]
  have hB : ‖B x‖ ≤ (a : ℝ) * ‖x‖ :=
    (B.le_opNorm x).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (norm_nonneg _))
  have hexp : Real.exp ‖B x‖ ≤ cp ^ a * adelicHeight F G rho (π g) ^ (kp * a) := by
    calc
      _ ≤ Real.exp (‖x‖ * (a : ℝ)) := Real.exp_le_exp.mpr (by rwa [mul_comm])
      _ = Real.exp ‖x‖ ^ a := by rw [Real.exp_mul, Real.rpow_natCast]
      _ ≤ (cp * adelicHeight F G rho (π g) ^ kp) ^ a :=
        pow_le_pow_left₀ (Real.exp_nonneg _) hx a
      _ = _ := by rw [mul_pow, pow_mul]
  rw [heval]
  calc
    _ ≤ ‖R‖ * ‖Φ 1‖ := R.le_opNorm _
    _ ≤ (1 + ‖R‖) * (s * Real.exp ‖B x‖) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) hΦ₁ (norm_nonneg _) (by positivity)
    _ ≤ (1 + ‖R‖) * (s * (cp ^ a * adelicHeight F G rho (π g) ^ (kp * a))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp hs) (by positivity)
    _ = _ := by ring

end Langlands.Covering.CentralCover
