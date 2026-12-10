import Langlands.Covering.CentralCoverEisensteinSystemDominationStatement
import Langlands.Covering.CentralCoverEisensteinCuspidalRows
import Langlands.Covering.CentralCoverRegularEisensteinMainSystem
import Langlands.Covering.CentralCoverLocalFinitenessSolutionAutomorphy
import Langlands.Covering.CentralCoverScalarEquations

/-! The homogeneous covering equations together with the analytic cuspidal rows
characterize the Eisenstein series at regular parameters. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints Langlands.Analysis.Meromorphic
open Langlands.Automorphic.GroupSchemeFunctions

set_option maxHeartbeats 3000000 in
theorem coverEisensteinSystemDomination : CoverEisensteinSystemDominationStatement.{u,v} := by
  classical
  intro F instField instNumberField G P M U A instAffineHom instAffineG instAffineP
    p instClosedP iU l a r instMonoT instWeyl instMonoA hA hT hRed hU
    E instGroup instTop instTopGroup π σ jU hπ hσ hjU K hK N d rho hN hrho hsmooth hcalc φ hKmax hφ
  let : Smooth G.X.hom := hsmooth.smooth
  let Ki := K.comap (ofInfinite F G).toMonoidHom
  let Δ := simpleRelativeRoots r.data.i r.data.ν
  let : Finite Δ := r.finite_simpleRoots.to_subtype
  let : Fintype Δ := Fintype.ofFinite Δ
  let : Small.{v} Δ := small_of_injective.{v} (Fintype.equivFin Δ).injective
  obtain ⟨Ua, hUa, rootMap, hClosed, t, nZ, z, D, hcompact, Rmain, L, hLev, hComp, hMain⟩ :=
    coverRegularEisensteinMainSystem (iU := iU) (σ := σ) (jU := jU)
      rho hN hrho hsmooth hcalc r hA hT hπ hK φ hRed hU hσ hjU hKmax hφ
  obtain ⟨Rcus, hCus⟩ := coverEisensteinCuspidalRows hK r hA hT hπ hσ hjU rho hN hrho
    hsmooth hcalc φ hRed hU hKmax hφ
  refine ⟨max Rmain Rcus, fun n e W hW => ?_⟩
  obtain ⟨X, hAd, hFinKernel, hRegular⟩ := hMain n e
  obtain ⟨R₁, hRegular⟩ := hRegular W hW
  refine ⟨r.data.T, r.data.i, r.data.ν, r.isCompatible.maximalSplit, r.isCompatible.generic,
    Ua, hUa, rootMap, hClosed, t, nZ, z, D, X, hAd, L, hLev, hComp, max R₁ 0, fun R hR => ?_⟩
  let V := UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
  let value := UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
  obtain ⟨eq₁, hana₁, hmainEq⟩ := X.coverMainSystemAnalytic hπ σ hsmooth hcalc rho hN hrho R L D
    hAd hcompact
  obtain ⟨Ix, eq₂, rhs₂, hana₂, hcusRegular⟩ := hCus n e.toLinearMap W R L
    ((le_max_right R₁ 0).trans hR)
  let : Small.{v} X.EquationIndex := inferInstanceAs
    (Small.{v} ((X.Idx × E) ⊕ ((Δ ⊕ Fin nZ) × E)))
  let ix := (equivShrink X.EquationIndex).symm
  let incl : W → (⊤ : TopologicalSpace.Opens (Fin n → ℂ)) :=
    TopologicalSpace.Opens.inclusion le_top
  have hIncl : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) incl :=
    (contMDiff_inclusion (I := 𝓘(ℂ, Fin n → ℂ)) (n := 1) le_top).mdifferentiable one_ne_zero
  let Rows := Shrink.{v} X.EquationIndex ⊕ Ix
  let eqn : Rows → W → V →L[ℂ] ℂ :=
    Sum.elim (fun i q => eq₁ (ix i) (incl q)) eq₂
  let rhs : Rows → W → ℂ := Sum.elim (fun _ _ => 0) rhs₂
  have hAnalytic : IsAnalyticSystem 𝓘(ℂ, Fin n → ℂ) eqn rhs := by
    constructor
    · rintro (i | i)
      · intro f m
        exact ((mdifferentiableOn_univ.mp (hana₁.1 (ix i) f m)).comp hIncl).mdifferentiableOn
      · exact hana₂.1 i
    · rintro (i | i) m
      · exact ((mdifferentiableOn_univ.mp (hana₁.2 (ix i) m)).comp hIncl).mdifferentiableOn
      · exact hana₂.2 i m
  have hDom (q : W) : systemSolutions eqn rhs q ⊆ X.solutions hπ D rho hN hrho hsmooth hcalc R L (incl q) := by
    intro f hf
    rw [← hmainEq]
    intro i
    simpa only [eqn, rhs, Sum.elim_inl, Equiv.apply_symm_apply] using hf (Sum.inl (ix.symm i))
  have hAuto (q : W) (f : V) (hf : f ∈ systemSolutions eqn rhs q) :
      IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Ki rho (value f) :=
    coverLocalFinitenessSolutionAutomorphy hπ hsmooth hcalc D X rho hN hrho R L hRed
      r.isCompatible.maximalSplit r.isCompatible.generic hσ hAd Ki hFinKernel hLev hComp
      (incl q) f (hDom q hf)
  refine ⟨Rows, eqn, rhs, hAnalytic, hDom, ?_, hAuto⟩
  intro q hReg
  have hReg₁ := ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left Rmain Rcus) hReg
  have hReg₂ := ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_right Rmain Rcus) hReg
  obtain ⟨f₀, hf₁, hf₀⟩ := hRegular R ((le_max_left R₁ 0).trans hR) q q.property hReg₁
  have hf₂ := (hcusRegular q hReg₂).1 f₀ hf₀
  have hSol₀ : f₀ ∈ systemSolutions eqn rhs q := by
    rintro (i | i)
    · have hEq : f₀ ∈ systemSolutions eq₁ (fun _ _ => (0 : ℂ)) (incl q) := by
        rw [hmainEq]
        exact hf₁
      exact hEq (ix i)
    · exact hf₂ i
  refine ⟨f₀, hf₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hSol₀, fun f hf => ?_⟩⟩
  let Aauto := coverAutomorphicFunctionsOn hπ rho hN hsmooth hcalc σ.range Ki
  have hDifference : value (f - f₀) ∈ Aauto := by
    change value f - value f₀ ∈ Aauto
    exact Aauto.sub_mem (hAuto q f hf) (hAuto q f₀ hSol₀)
  apply sub_eq_zero.mp
  apply (hcusRegular q hReg₂).2 (f - f₀) hDifference
  intro i
  have hf₂' : eq₂ i q f = rhs₂ i q := hf (Sum.inr i)
  rw [map_sub, hf₂', hf₂ i, sub_self]

end Langlands.Covering.CentralCover
