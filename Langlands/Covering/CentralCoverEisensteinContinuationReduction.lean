import Langlands.Covering.CentralCoverEisensteinAnalyticSystemStatement
import Langlands.Covering.CentralCoverUniformGrowthFrechetInstances
import Langlands.Global.AdelicEisensteinContinuationReduction

/-! # Meromorphic continuation of Eisenstein series on a covering from an analytic system

The principle of meromorphic continuation (holomorphic part,
`MeromorphicContinuationHolomorphicStatement`) and the analytic system characterizing
Eisenstein series on a finite central covering (`CoverEisensteinAnalyticSystemStatement`)
imply the meromorphic continuation of Eisenstein series on the covering
(`CoverEisensteinMeromorphicContinuationStatement`). The argument is the one for linear groups
in `Langlands.Global.AdelicEisensteinContinuationReduction`, whose gluing lemmas it reuses;
the Fréchet spaces on the covering are locally convex Hausdorff spaces because `π` is a
covering map (`Langlands.Covering.CentralCoverUniformGrowthFrechetInstances`). -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct Set Metric Filter
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
  Langlands.Analysis.Meromorphic Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
  (AdelicDifferentialCommutator AdelicEnvelopingAlgebra InfinitePlotSmoothFunctions)

section Zero

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E]

/-- The preimage in the covering of the finite adelic points `G(𝔸_f)`: the points of `E`
whose image has archimedean component `1`. -/
def finiteAdelicPreimage (π : E →* AdelicGroupPoints F G) : Subgroup E :=
  (AdelicGroupPoints.infinite F G).toMonoidHom.ker.comap π

/-- The preimage of `G(𝔸_f)` is a finite-level subgroup. -/
theorem isFiniteLevelSubgroup_finiteAdelicPreimage (π : E →* AdelicGroupPoints F G) :
    IsFiniteLevelSubgroup π (finiteAdelicPreimage π) :=
  ⟨fun _ hy => hy, univ, univ_mem, fun _ _ hy => hy⟩

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- For a covering map, the zero function is an automorphic function on `Γ \ E` for every
`Γ` and `Kinf`. -/
theorem zero_isCoverAutomorphicFunctionOn {π : E →* AdelicGroupPoints F G}
    (hπ : IsCoveringMap π) (Γ : Subgroup E) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) :
    IsCoverAutomorphicFunctionOn hsmooth hcalc π Γ Kinf rho 0 := by
  have h0 : ∀ e : E, IsArchimedeanSlice π 0 e (0 : InfinitePlotSmoothFunctions F G).val :=
    fun _ => Eventually.of_forall fun _ _ _ => rfl
  refine ⟨fun _ _ _ => rfl, ⟨continuous_const, fun e => ⟨0, h0 e⟩, finiteAdelicPreimage π,
    isFiniteLevelSubgroup_finiteAdelicPreimage π, fun _ _ _ => rfl⟩, ?_, ?_,
    ⟨1, one_pos, 0, fun _ => by simp⟩⟩
  · have hspan : Submodule.span ℂ (Set.range fun k : infiniteSubgroupPreimage π Kinf =>
        fun e : E => (0 : E → ℂ) (e * k)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      rfl
    unfold IsInfiniteSubgroupFinite
    rw [hspan]
    infer_instance
  · refine ⟨⊤, finite_quotient_top_restrictScalars ℂ _, fun z _ e h hh => ?_⟩
    change (plotSmoothEnvelopingAction F G hsmooth hcalc (z : AdelicEnvelopingAlgebra F G hsmooth)
      h).val 1 = 0
    rw [plotSmoothEnvelopingAction_slice_eq hcalc hπ hh (h0 e), map_zero]
    rfl

end Zero

/-- **Reduction.** The holomorphic part of the principle of meromorphic continuation and the
analytic system characterizing Eisenstein series on finite central coverings imply the
meromorphic continuation of Eisenstein series on finite central coverings. -/
theorem coverEisensteinMeromorphicContinuation_of_analyticSystem
    (hprin : MeromorphicContinuationHolomorphicStatement.{0, 0, v, v, 0})
    (hS : CoverEisensteinAnalyticSystemStatement.{u, v}) :
    CoverEisensteinMeromorphicContinuationStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ _ π σ jU hπ hσ hjU K hK N d
    rho hN hrho hsmooth hcalc φ hKmax hφ
  obtain ⟨R₀, hsys⟩ := hS F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU K hK rho hN
    hrho hsmooth hcalc φ hKmax hφ
  -- Case 1: no linear coordinate system; the second clause is vacuous.
  by_cases hcoord : ∃ n : ℕ, Nonempty ((Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P)
  swap
  · exact ⟨eisensteinSeries hK π σ φ, ⟨R₀, fun _ _ => rfl⟩,
      fun n e _ => absurd ⟨n, ⟨e⟩⟩ hcoord⟩
  obtain ⟨n₀, ⟨e₀⟩⟩ := hcoord
  -- Case 2: no `R₀`-regular parameter; the zero function works.
  by_cases hreg : ∃ t₀ : Fin n₀ → ℂ, r.IsRegularParameter hA hT R₀ (e₀ t₀)
  swap
  · simp only [not_exists] at hreg
    refine ⟨0, ⟨R₀, fun lam hlam => absurd (by rwa [LinearEquiv.apply_symm_apply] :
      r.IsRegularParameter hA hT R₀ (e₀ (e₀.symm lam))) (hreg _)⟩, ?_⟩
    intro n e s₀
    let B : TopologicalSpace.Opens (Fin n → ℂ) := ⟨ball s₀ 1, isOpen_ball⟩
    have : ConnectedSpace B :=
      connectedSpace_of_convex (B := B) (convex_ball s₀ 1) ⟨s₀, mem_ball_self one_pos⟩
    exact ⟨B, mem_ball_self one_pos, 0, finiteAdelicPreimage π,
      isFiniteLevelSubgroup_finiteAdelicPreimage π, 0, univ, isMeromorphicOn_zero,
      fun s _ => ⟨rfl, zero_isCoverAutomorphicFunctionOn hsmooth hcalc hπ.isCoveringMap _ _ rho⟩⟩
  -- Case 3: glue the continuations obtained on balls containing a fixed regular anchor.
  obtain ⟨t₀, ht₀⟩ := hreg
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.mp (isOpen_setOf_isRegularParameter r hA hT hG R₀ e₀) t₀ ht₀
  let Areg : Set (ComplexCharacterParameter F P) := {lam | r.IsRegularParameter hA hT R₀ lam}
  let Anch : Set (ComplexCharacterParameter F P) := e₀.symm ⁻¹' ball t₀ ε
  have hAReg : Anch ⊆ Areg := by
    intro lam hlam
    have h : r.IsRegularParameter hA hT R₀ (e₀ (e₀.symm lam)) := hball hlam
    rwa [LinearEquiv.apply_symm_apply] at h
  have hAne : Anch.Nonempty := ⟨e₀ t₀, by simp [Anch, hε]⟩
  have hAo : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
      IsOpen (e ⁻¹' Anch) := fun n e =>
    isOpen_ball.preimage (LinearMap.continuous_of_finiteDimensional (e.trans e₀.symm).toLinearMap)
  have hAb : ∀ (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter F P),
      Bornology.IsBounded (e ⁻¹' Anch) := by
    intro n e
    let T := (e₀.trans e.symm).toLinearMap
    have hT' : Continuous T := LinearMap.continuous_of_finiteDimensional T
    refine ((isCompact_closedBall t₀ ε).image hT').isBounded.subset fun t ht => ?_
    refine ⟨e₀.symm (e t), ball_subset_closedBall ht, ?_⟩
    simp [T]
  let Sp : ℝ × Subgroup E → Type v := fun j =>
    UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho j.1 j.2
  let toFun : ∀ j, Sp j → E → ℂ := fun j =>
    UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho j.1 j.2
  let ev : ∀ j, E → Sp j →L[ℂ] ℂ := fun j x =>
    UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho j.1 j.2 x
  have hev : ∀ j x v, ev j x v = toFun j v x := fun j x v =>
    UniformGrowthFrechetSpace.evalCLM_apply hsmooth hcalc rho π σ hN hrho j.1 j.2 x v
  let Eis : ComplexCharacterParameter F P → E → ℂ := fun lam => eisensteinSeries hK π σ φ lam
  refine ⟨gluedContinuation Sp toFun Eis Areg Anch,
    ⟨R₀, fun lam hlam => gluedContinuation_of_mem lam hlam⟩, ?_⟩
  intro n e s₀
  obtain ⟨ρ, hρ⟩ := ((hAb n e).insert s₀).subset_ball 0
  let B : TopologicalSpace.Opens (Fin n → ℂ) := ⟨ball 0 ρ, isOpen_ball⟩
  have hBc : Convex ℝ (B : Set (Fin n → ℂ)) := convex_ball 0 ρ
  have hAB : e ⁻¹' Anch ⊆ B := fun t ht => hρ (mem_insert_of_mem _ ht)
  obtain ⟨R, L, hL, Idx, eqn, c, han, hlft, hunq, haut⟩ := hsys n e B isBounded_ball
  have hAne' : (e ⁻¹' Anch).Nonempty := ⟨e.symm (e₀ t₀), by simp [Anch, hε]⟩
  have := UniformGrowthFrechetSpace.isTopologicalAddGroup hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  have := UniformGrowthFrechetSpace.continuousSMul hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  have := UniformGrowthFrechetSpace.locallyConvexSpace hsmooth hcalc rho π σ hN hrho R L
    hπ.isCoveringMap
  obtain ⟨v, hv, hmer⟩ := exists_meromorphic_unique_solution hprin B hBc eqn c han hlft
    (hAo n e) hAB hAne' fun s hs => by
      obtain ⟨w, -, hw⟩ := hunq s (hAReg hs)
      exact ⟨w, hw⟩
  have hagree : ∀ s ∈ uniqueSolutionLocus eqn c, e (s : Fin n → ℂ) ∈ Areg →
      toFun (R, L) (v s) = Eis (e s) := by
    intro s hs hsreg
    obtain ⟨w, hw, hsol⟩ := hunq s hsreg
    have hvw : v s = w := Set.singleton_eq_singleton_iff.mp ((hv s hs).symm.trans hsol)
    rw [hvw]
    exact hw
  refine ⟨B, hρ (mem_insert _ _), R, L, hL, v, uniqueSolutionLocus eqn c, hmer, fun s hs => ?_⟩
  have hval : gluedContinuation Sp toFun Eis Areg Anch (e s) = toFun (R, L) (v s) :=
    gluedContinuation_eq ev hev hAReg hAne hAo
      ⟨n, e, B, (R, L), uniqueSolutionLocus eqn c, v, hBc, hAB, hmer, hagree, s, hs, rfl, rfl⟩
  refine ⟨hval.symm, ?_⟩
  rw [hval]
  exact haut s (v s) (by rw [hv s hs]; exact mem_singleton _)

end Langlands.Covering.CentralCover
