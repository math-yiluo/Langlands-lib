import Langlands.Covering.CentralCoverUniformGrowthClosed
import Langlands.Covering.CentralCoverUniformGrowthTaylorStatement
import Langlands.Automorphic.GroupSchemeUniformGrowthHolomorphy
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Taylor coefficients in the uniform-growth Fréchet spaces on a covering -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry Filter Topology Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global
open Langlands.Automorphic.GroupSchemeFunctions (AdelicEnvelopingAlgebra AdelicDifferentialCommutator)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
  (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

local notation "UEA" => AdelicEnvelopingAlgebra F G hsmooth

local notation "𝔉" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L

local notation "B" => lp (fun _ : E => ℂ) ∞

variable {U : Set ℂ}

/-- A weakly holomorphic curve has a weak derivative in the space at every point of its
domain: the difference quotients converge in every derivative coordinate, by norm
analyticity of each coordinate, and the limit lies in the closed range of the coordinates. -/
private theorem exists_weakDerivative (hπ : IsFiniteCentralCovering π)
    (hL : IsFiniteLevelSubgroup π L) (hU : IsOpen U) (f : ℂ → 𝔉)
    (hf : ∀ test : 𝔉 →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (f s)) U) (z : U) :
    ∃ v : 𝔉, ∀ test : 𝔉 →L[ℂ] ℂ, HasDerivAt (fun s => test (f s)) (test v) z.val := by
  let T := UniformGrowthFrechetSpace.derivativeCoordinates hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  let D := weightedDerivativeCLM hsmooth hcalc rho π σ hN hrho R L hπ.isCoveringMap
  let q (w : ℂ) : 𝔉 := (w - z.val)⁻¹ • (f w - f z.val)
  let v (a : UEA) : B := deriv (fun w => D a (f w)) z.val
  have hT : Tendsto (T ∘ q) (𝓝[≠] z.val) (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro a
    have ha : AnalyticOnNhd ℂ (fun w => D a (f w)) U :=
      Langlands.Analysis.analyticOnNhd_of_dual_differentiable hU
        (fun test : B →L[ℂ] ℂ => hf (test.comp (D a)))
    have hd := ((ha z.val z.property).differentiableAt).hasDerivAt.tendsto_slope
    change Tendsto (fun w => D a (q w)) (𝓝[≠] z.val) (𝓝 (v a))
    rw [show (fun w => D a (q w)) = slope (fun w => D a (f w)) z.val from by
      funext w
      simp only [slope_def_module, q, map_smul, map_sub]]
    exact hd
  have hClosed := UniformGrowthFrechetSpace.isClosed_range_derivativeCoordinates hsmooth hcalc
    rho π σ hN hrho R L hπ hL
  obtain ⟨g, hg⟩ := hClosed.mem_of_tendsto hT (Eventually.of_forall fun w => ⟨q w, rfl⟩)
  have hq : Tendsto q (𝓝[≠] z.val) (𝓝 g) := by
    apply (UniformGrowthFrechetSpace.isInducing_derivativeCoordinates hsmooth hcalc rho π σ hN
      hrho R L hπ.isCoveringMap).tendsto_nhds_iff.mpr
    rwa [hg]
  refine ⟨g, fun test => hasDerivAt_iff_tendsto_slope.mpr ?_⟩
  rw [show slope (fun w => test (f w)) z.val = test ∘ q from by
    funext w
    simp only [slope_def_module, Function.comp_apply, q, map_sub, map_smul]]
  exact (test.continuous.tendsto g).comp hq

/-- Iterating the weak derivative: the `n`-th derivatives of the scalar curves
`t ↦ ℓ (f t)` on `U` are read by one curve in the space. -/
private theorem exists_iteratedWeakDerivative (hπ : IsFiniteCentralCovering π)
    (hL : IsFiniteLevelSubgroup π L) (hU : IsOpen U) (f : ℂ → 𝔉)
    (hf : ∀ test : 𝔉 →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (f s)) U) (n : ℕ) :
    ∃ g : ℂ → 𝔉, ∀ (z : U) (test : 𝔉 →L[ℂ] ℂ),
      test (g z.val) = iteratedDeriv n (fun t => test (f t)) z.val := by
  classical
  have han (test : 𝔉 →L[ℂ] ℂ) (i : ℕ) :
      AnalyticOnNhd ℂ (iteratedDeriv i (fun t => test (f t))) U := by
    induction i with
    | zero => simpa only [iteratedDeriv_zero] using (hf test).analyticOnNhd hU
    | succ i hi => rw [iteratedDeriv_succ]; exact hi.deriv
  induction n with
  | zero => exact ⟨f, fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨g, hg⟩ := ih
    have hEg (test : 𝔉 →L[ℂ] ℂ) :
        EqOn (fun t => test (g t)) (iteratedDeriv n (fun t => test (f t))) U :=
      fun _ hz => hg ⟨_, hz⟩ test
    have hdg (test : 𝔉 →L[ℂ] ℂ) : DifferentiableOn ℂ (fun t => test (g t)) U :=
      (han test n).differentiableOn.congr (hEg test)
    let jet (z : U) := Classical.choose
      (exists_weakDerivative hsmooth hcalc rho π σ hN hrho R L hπ hL hU g hdg z)
    refine ⟨fun t => if ht : t ∈ U then jet ⟨t, ht⟩ else 0, fun z test => ?_⟩
    simp only [dite_eq_left z.property, iteratedDeriv_succ]
    have hd := Classical.choose_spec
      (exists_weakDerivative hsmooth hcalc rho π σ hN hrho R L hπ hL hU g hdg z) test
    have hEv : (fun t => test (g t)) =ᶠ[𝓝 z.val] iteratedDeriv n (fun t => test (f t)) := by
      filter_upwards [hU.mem_nhds z.property] with t ht using hEg test ht
    exact hd.deriv.symm.trans hEv.deriv_eq

/-- **Taylor coefficients of weakly holomorphic curves** in the uniform-growth Fréchet spaces
on a finite central covering. -/
theorem coverUniformGrowthTaylor : CoverUniformGrowthTaylorStatement.{u, v} := by
  intro F _ _ G _ E _ _ _ N d hsmooth hcalc rho hN hrho π σ R L hπ hL U f hU hf n z hz
  obtain ⟨g, hg⟩ :=
    exists_iteratedWeakDerivative hsmooth hcalc rho π σ hN hrho R L hπ hL hU f hf n
  exact ⟨g z, fun ℓ => hg ⟨z, hz⟩ ℓ⟩

end Langlands.Covering.CentralCover
