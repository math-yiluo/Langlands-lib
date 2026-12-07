import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances
import Langlands.Covering.CentralCoverAutomorphicForms
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.Normed.Module.DoubleDual
import Langlands.Analysis.Meromorphic.ContinuationUniqueness
import Langlands.Analysis.Meromorphic.IdentityTheorem
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-!
# Evaluation on the Fréchet spaces of uniform moderate growth on a covering

On the space `UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L` of functions on a
covering `E` of `G(𝔸)`, the weighted derivative of order `1` is `f ↦ (e ↦ f(e) ‖π e‖^{-R})`
(`weightedDerivative_one_apply`). It is a continuous linear map into the bounded functions
(`weightedOneCLM`), and evaluation at a point is a continuous linear form (`evalCLM`). A family
`t ↦ h t` all of whose compositions with continuous linear forms are continuous on a compact set
`K` is bounded there for the weighted supremum norm (`exists_bound_weightedOne`), by the uniform
boundedness principle; so its values are bounded on `K × C` for every set `C` on which `‖π e‖` is
bounded (`exists_bound_toFun`).
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry NumberField Filter Topology
open scoped CategoryTheory.MonObj ENNReal Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicEnvelopingAlgebra AdelicDifferentialCommutator InfinitePlotSmoothFunctions)

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  {N : ℕ} (rho : Langlands.GroupScheme.MatrixRepresentation G (Fin N))
  (π : E →* AdelicGroupPoints F G) (σ : AdelicGroupPoints.rationalSubgroup F G →* E)
  (hN : 0 < N) (hrho : GroupScheme.IsClosedSubgroup rho) (R : ℝ) (L : Subgroup E)

/-- The weight `‖π e‖^R`. -/
def growthWeight (e : E) : ℝ := RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ R

omit [IsAffine G.X.left] [TopologicalSpace E] in
include hN in
theorem growthWeight_pos (e : E) : 0 < growthWeight rho π R e :=
  Real.rpow_pos_of_pos (RepresentationGrowth.adelicSourceNorm_pos F G rho hN (π e)) R

/-- The weighted derivative of order `1`, as a continuous linear map into the bounded functions. -/
def weightedOneCLM :
    UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ]
      lp (fun _ : E => ℂ) ∞ where
  toFun := weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1
  map_add' f g := by
    apply lp.ext
    funext e
    change weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 (f + g) e =
      weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 f e +
        weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 g e
    rw [weightedDerivative_one_apply, weightedDerivative_one_apply,
      weightedDerivative_one_apply, ← add_mul]
    rfl
  map_smul' z f := by
    apply lp.ext
    funext e
    change weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 (z • f) e =
      z • weightedDerivative hsmooth hcalc rho π σ hN hrho R L 1 f e
    rw [weightedDerivative_one_apply, weightedDerivative_one_apply, smul_eq_mul, ← mul_assoc]
    rfl
  cont := continuous_iInf_dom continuous_induced_dom

theorem weightedOneCLM_apply (f : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L)
    (e : E) :
    weightedOneCLM hsmooth hcalc rho π σ hN hrho R L f e =
      UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f e *
        ((growthWeight rho π R e : ℝ) : ℂ)⁻¹ :=
  weightedDerivative_one_apply hsmooth hcalc rho π σ hN hrho R L f e

/-- Evaluation at a point of the covering, a continuous linear form. -/
def evalCLM (e : E) : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ :=
  ((growthWeight rho π R e : ℝ) : ℂ) •
    (lp.evalCLM ℂ (fun _ : E => ℂ) ∞ e).comp (weightedOneCLM hsmooth hcalc rho π σ hN hrho R L)

theorem evalCLM_apply (e : E) (f : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L) :
    evalCLM hsmooth hcalc rho π σ hN hrho R L e f =
      UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L f e := by
  have hne : ((growthWeight rho π R e : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (growthWeight_pos rho π hN R e).ne'
  change ((growthWeight rho π R e : ℝ) : ℂ) * weightedOneCLM hsmooth hcalc rho π σ hN hrho R L f e
    = _
  rw [weightedOneCLM_apply, mul_comm, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- **Uniform boundedness.** If every continuous linear form composed with `h` is continuous on
the compact set `K`, then `h` is bounded on `K` for the weighted supremum norm. -/
theorem exists_bound_weightedOne {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {h : T → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L}
    (hh : ∀ φ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
      ContinuousOn (fun t => φ (h t)) K) :
    ∃ B : ℝ, ∀ t ∈ K, ‖weightedOneCLM hsmooth hcalc rho π σ hN hrho R L (h t)‖ ≤ B := by
  set T₀ := weightedOneCLM hsmooth hcalc rho π σ hN hrho R L
  obtain ⟨B, hB⟩ := banach_steinhaus
    (g := fun t : K => NormedSpace.inclusionInDoubleDual ℂ (lp (fun _ : E => ℂ) ∞) (T₀ (h t)))
    (fun φ => by
      obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn (hh (φ.comp T₀))
      exact ⟨c, fun t => by simpa using hc t t.2⟩)
  refine ⟨B, fun t ht => ?_⟩
  calc ‖T₀ (h t)‖ = ‖NormedSpace.inclusionInDoubleDualLi ℂ (T₀ (h t))‖ :=
        ((NormedSpace.inclusionInDoubleDualLi (E := lp (fun _ : E => ℂ) ∞) ℂ).norm_map _).symm
    _ ≤ B := hB ⟨t, ht⟩

/-- The values of such a family are bounded on `K × C` when the weight is bounded on `C`. -/
theorem exists_bound_toFun {T : Type*} [TopologicalSpace T] {K : Set T} (hK : IsCompact K)
    {h : T → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L}
    (hh : ∀ φ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
      ContinuousOn (fun t => φ (h t)) K) {C : Set E} {A : ℝ}
    (hA : ∀ e ∈ C, growthWeight rho π R e ≤ A) :
    ∃ B : ℝ, ∀ t ∈ K, ∀ e ∈ C,
      ‖UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (h t) e‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_weightedOne hsmooth hcalc rho π σ hN hrho R L hK hh
  refine ⟨max B 0 * A, fun t ht e he => ?_⟩
  have hw := growthWeight_pos rho π hN R e
  have h1 : ‖weightedOneCLM hsmooth hcalc rho π σ hN hrho R L (h t) e‖ ≤ max B 0 :=
    (lp.norm_apply_le_norm (by simp) _ e).trans ((hB t ht).trans (le_max_left _ _))
  rw [weightedOneCLM_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hw, ← div_eq_mul_inv, div_le_iff₀ hw] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hA e he) (le_max_right _ _))

open Langlands.Analysis.Meromorphic in
/-- **Uniform bounds from Fréchet meromorphy.** Let `F'` be meromorphic, with domain of
holomorphy `D`, on an open set `B ⊆ ℂᵐ`, with values in the Fréchet space of uniform moderate
growth. Near every point `ν₀ ∈ B` there are a scalar `d`, analytic at `ν₀` and not identically zero
near `ν₀`, an open neighbourhood `W ⊆ B` of `ν₀` and a family `H ν e`, holomorphic in `ν ∈ W` for
every `e` and bounded on `W × C` for every set `C` on which the weight is bounded.
For each `ν ∈ W`, `H ν` is continuous and invariant under the rational lift. On `D ∩ W` one has
`d(ν) · F'(ν)(e) = H ν e`. -/
theorem exists_uniform_of_isMeromorphicOn {m : ℕ} {B : TopologicalSpace.Opens (Fin m → ℂ)}
    {F' : B → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L} {D : Set B}
    (hF : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) F' D) (ν₀ : B) :
    ∃ d : (Fin m → ℂ) → ℂ, AnalyticAt ℂ d (ν₀ : Fin m → ℂ) ∧
      ¬ d =ᶠ[𝓝 (ν₀ : Fin m → ℂ)] 0 ∧
      ∃ W : Set (Fin m → ℂ), IsOpen W ∧ (ν₀ : Fin m → ℂ) ∈ W ∧ W ⊆ B ∧
      DifferentiableOn ℂ d W ∧
      ∃ H : (Fin m → ℂ) → E → ℂ, (∀ e, DifferentiableOn ℂ (fun ν => H ν e) W) ∧
        (∀ C : Set E, (∃ A : ℝ, ∀ e ∈ C, growthWeight rho π R e ≤ A) →
          ∃ M : ℝ, ∀ ν ∈ W, ∀ e ∈ C, ‖H ν e‖ ≤ M) ∧
        (∀ ν ∈ W, Continuous (H ν) ∧ IsLeftInvariantUnder σ.range (H ν)) ∧
        ∀ ν : B, ν ∈ D → (ν : Fin m → ℂ) ∈ W → ∀ e : E,
          d ν * UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (F' ν) e =
            H ν e := by
  classical
  obtain ⟨-, -, -, hloc⟩ := hF
  obtain ⟨W', hW'o, hW'c, hν₀W', g, h, hg, ⟨s, hsW', hgs⟩, hh, heq⟩ := hloc ν₀
  set Wa : Set (Fin m → ℂ) := Subtype.val '' W' with hWa
  have hWao : IsOpen Wa := B.isOpen.isOpenMap_subtype_val W' hW'o
  have hWac : IsPreconnected Wa :=
    hW'c.isPreconnected.image _ continuous_subtype_val.continuousOn
  have hν₀Wa : (ν₀ : Fin m → ℂ) ∈ Wa := ⟨ν₀, hν₀W', rfl⟩
  have hWaB : Wa ⊆ B := by
    rintro _ ⟨t, -, rfl⟩
    exact t.2
  have hdd : DifferentiableOn ℂ (extendOpens g) Wa := differentiableOn_extendOpens hW'o hg
  have hcomp : ∀ φ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
      DifferentiableOn ℂ (extendOpens fun t => φ (h t)) Wa :=
    fun φ => differentiableOn_extendOpens hW'o (hh φ)
  obtain ⟨ρ, hρ, hρWa⟩ : ∃ ρ > 0, Metric.closedBall (ν₀ : Fin m → ℂ) ρ ⊆ Wa := by
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hWao _ hν₀Wa
    exact ⟨ε / 2, by positivity, (Metric.closedBall_subset_ball (by linarith)).trans hεW⟩
  have hballWa : Metric.ball (ν₀ : Fin m → ℂ) ρ ⊆ Wa :=
    Metric.ball_subset_closedBall.trans hρWa
  refine ⟨extendOpens g, Langlands.Analysis.SeveralComplex.analyticAt_of_differentiableOn hWao hdd hν₀Wa, ?_,
    Metric.ball (ν₀ : Fin m → ℂ) ρ, Metric.isOpen_ball, Metric.mem_ball_self hρ,
    hballWa.trans hWaB, hdd.mono hballWa, fun ν e => extendOpens (fun t =>
      evalCLM hsmooth hcalc rho π σ hN hrho R L e (h t)) ν, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hz := eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hdd hWao hWac hν₀Wa h0
      (⟨s, hsW', rfl⟩ : (s : Fin m → ℂ) ∈ Wa)
    rw [extendOpens_coe] at hz
    exact hgs hz
  · intro e
    exact (hcomp (evalCLM hsmooth hcalc rho π σ hN hrho R L e)).mono hballWa
  · rintro C ⟨A, hA⟩
    let k : (Fin m → ℂ) → UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L :=
      extendOpens h
    have hk : ∀ φ : UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L →L[ℂ] ℂ,
        ContinuousOn (fun t => φ (k t)) (Metric.closedBall (ν₀ : Fin m → ℂ) ρ) := by
      intro φ
      have heqk : (fun t => φ (k t)) = extendOpens fun t => φ (h t) := by
        funext t
        simp only [k, extendOpens]
        split_ifs <;> simp
      rw [heqk]
      exact (hcomp φ).continuousOn.mono hρWa
    obtain ⟨M, hM⟩ := exists_bound_toFun hsmooth hcalc rho π σ hN hrho R L
      (isCompact_closedBall _ _) hk hA
    refine ⟨M, fun ν hν e he => ?_⟩
    have hνB : ν ∈ B := hWaB (hballWa hν)
    have h1 : extendOpens (fun t => evalCLM hsmooth hcalc rho π σ hN hrho R L e (h t)) ν =
        UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L (k ν) e := by
      simp only [k, extendOpens, hνB, dite_true, evalCLM_apply]
    beta_reduce
    rw [h1]
    exact hM ν (Metric.ball_subset_closedBall hν) e he
  · intro ν hν
    have hνB : ν ∈ B := hWaB (hballWa hν)
    let f : uniformGrowthLevelSubmodule hsmooth hcalc rho π σ R L := h ⟨ν, hνB⟩
    have heqf : (fun e => extendOpens
        (fun t => evalCLM hsmooth hcalc rho π σ hN hrho R L e (h t)) ν) = f.val := by
      funext e
      simp only [extendOpens, hνB, dite_true, evalCLM_apply]
      rfl
    beta_reduce
    rw [heqf]
    exact ⟨f.property.2.1, f.property.1⟩
  · intro ν hνD hνW e
    obtain ⟨t, htW', htν⟩ := hballWa hνW
    obtain rfl : t = ν := Subtype.val_injective htν
    have h2 := congrArg (evalCLM hsmooth hcalc rho π σ hN hrho R L e) (heq t ⟨hνD, htW'⟩)
    rw [map_smul, smul_eq_mul, evalCLM_apply, evalCLM_apply] at h2
    beta_reduce
    rw [extendOpens_coe, extendOpens_coe, evalCLM_apply, h2]

end Langlands.Covering.CentralCover
