import Langlands.Covering.CentralCoverEisensteinTheorem
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstanceReduction
import Langlands.Covering.KazhdanPatterson.KPCoverKFiniteConstantTermStatement
import Langlands.Covering.KazhdanPatterson.KPCoverSmoothConstantTermReduction
import Langlands.Analysis.Meromorphic.CoordinateGluing
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermMeromorphyProof

/-!
# Borel expansion from the compact-finite Eisenstein continuation

Point evaluation of the local Fréchet representatives gives scalar meromorphy with one
holomorphy domain for all evaluations of a single section. This suffices for the Borel
expansion even when the prescribed continuations have other domains.
-/

noncomputable section

open private eq_of_isKPEisensteinContinuation exists_uniformDenominator_of_frechet
  regular_of_uniformDenominator isMeromorphicOn_univ_of_differentiable
  differentiable_kpWeylParameter from
  Langlands.Covering.KazhdanPatterson.KPCoverSmoothConstantTermReduction

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme NumberField
open scoped CategoryTheory.MonObj Manifold

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction


set_option maxHeartbeats 2000000 in
/-- Use the Fréchet continuation in the first clause of the covering instance for this
section and glue its scalar evaluations. -/
theorem kpCoverKFiniteConstantTermStatement_of_eisensteinInstance :
    KPCoverEisensteinInstanceStatement.{u} → KPCoverKFiniteConstantTermStatement.{u} := by
  intro h K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε haar hε hhaar
    ω l hω hl f hf hfK EP DP hEPmer hEP M' DM hM'mer hM' ν hνP hνM g
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hproj : Continuous (kpCoverProjection D) :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.continuous.comp
      (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  let hsmooth := GroupScheme.GeneralLinear.smoothOfRelativeDimensionStatement (Fin r)
    (CommRingCat.of K)
  let hcalc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hsmooth
  let ρ₀ : MatrixRepresentation (kpLinearScheme K r) (Fin r) := 𝟙 (kpLinearScheme K r)
  have hρ₀ : IsClosedSubgroup ρ₀ := by
    change IsClosedImmersion (𝟙 (kpLinearScheme K r).X.left)
    infer_instance
  obtain ⟨N, ρ₁, hN, hρ₁, -⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup ρ₀ hρ₀ hsmooth hcalc
  have : CompactSpace (AdeleQuotient K) := Langlands.Global.compactSpace_adeleQuotient K
  let B := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
  obtain ⟨Ψ, hΨcont, hFr⟩ :=
    (h K n hζ r c hc ρ J hJ s hs
      hcoeff hTor hOpen hπ ε haar hε hhaar).1 ρ₁ hN hρ₁ hsmooth hcalc ω l hω hl f hf hfK
  have hdata (t₀ : Fin r → ℂ) :
      HasLocalMeromorphicData (fun (g : D.cocycle.Extension) ν => Ψ ν g) t₀ := by
    obtain ⟨W, ht₀, R, L, -, F', DW, hF'm, hF'eq⟩ := hFr t₀
    refine hasLocalMeromorphicData_of_isMeromorphicOn hF'm
      (UniformGrowthFrechetSpace.evalCLM hsmooth hcalc ρ₁ (kpCoverProjection D)
        (kpCoverRationalLift D σ) hN hρ₁ R L) (fun t ht g => ?_) ht₀
    rw [Langlands.Covering.CentralCover.UniformGrowthFrechetSpace.evalCLM_apply,
      (hF'eq t ht).1]
  obtain ⟨V, hΨmer⟩ := exists_isMeromorphicOn_of_local hdata
  have heq := eq_of_isKPEisensteinContinuation hEP hΨcont hEPmer hΨmer
  have hloc := exists_uniformDenominator_of_frechet hproj hEPmer (hΨmer 1).1 (hΨmer 1).2.1 heq
    hFr
  have hDPo : IsOpen DP := (hEPmer 1).1
  have hDPd : Dense DP := (hEPmer 1).2.1
  have hEPc (x : (D).cocycle.Extension) : ContinuousOn (fun ν => EP ν x) DP :=
    ((isMeromorphicOn_iff.mp (hEPmer x)).2.2.1).continuousOn
  have hreg (ν₀ : Fin r → ℂ) (hν₀ : ν₀ ∈ DP) :
      (Continuous (EP ν₀) ∧
        IsLeftInvariantUnder (kpCoverRationalLift D σ).range (EP ν₀)) ∧
        IsLocallyUniformHolomorphicAt EP DP ν₀ := by
    obtain ⟨a, -, hane, W, hWo, hν₀W, ha, H, hH, hbound, hprop, hnum⟩ := hloc ν₀
    exact regular_of_uniformDenominator hWo hν₀W hDPo hDPd hν₀ ha hane hEPc hH hbound hprop hnum
  have hLmer : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => borelConstantTerm B (EP ν) g) DP := by
    refine isMeromorphicOn_borelConstantTerm_of_locallyUniform _ L hLc hL hLrat hDPo hDPd ?_
      (fun ν₀ hν₀ => (hreg ν₀ hν₀).2) ?_ g
    · intro ν hν
      obtain ⟨hcont, hi⟩ := (hreg ν hν).1
      rw [range_kpCoverRationalLift] at hi
      exact ⟨hcont, fun x g => hi (σ x) ⟨x, rfl⟩ g⟩
    · intro ν₀
      obtain ⟨a, ha₀, hane, W, hWo, hν₀W, -, H, hH, hbound, -, hnum⟩ := hloc ν₀
      exact ⟨a, ha₀, hane, W, hWo.mem_nhds hν₀W, H, hH, hbound, hnum⟩
  -- The right side is meromorphic on the common domain of the continued intertwining operators.
  let t₀ := (exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)).choose
  let DMall : Set (Fin r → ℂ) := ⋂ w, DM w
  have hDMo : IsOpen DMall := isOpen_iInter_of_finite fun w => (hM'mer w g).1
  have hDMd : Dense DMall := dense_iInter_of_isOpen (fun w => (hM'mer w g).1)
    (fun w => (hM'mer w g).2.1)
  have hterm (w : Equiv.Perm (Fin r)) : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
      (fun ν => borelHeightCharacter (kpWeylParameter w ν) t₀ * M' w ν g) DMall := by
    have hh : Differentiable ℂ (fun ν => borelHeightCharacter (kpWeylParameter w ν) t₀) :=
      (differentiable_borelHeightCharacter t₀).comp (differentiable_kpWeylParameter w)
    exact ((isMeromorphicOn_univ_of_differentiable hh).mul (hM'mer w g)).restrict_domain hDMo hDMd
      fun z hz => ⟨mem_univ z, mem_iInter.mp hz w⟩
  have hRmer : IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
      (fun ν => ∑ w : Equiv.Perm (Fin r),
        flatBorelFamily (kpNumberFieldAdelicProjection D) (M' w ν) (kpWeylParameter w ν) g)
      DMall :=
    isMeromorphicOn_sum Finset.univ hDMo hDMd fun w _ => hterm w
  -- The two sides agree in the range of absolute convergence.
  obtain ⟨a₀, ha₀⟩ := hEP
  choose RM hRM using hM'
  let R₁ : ℝ := max a₀ (∑ w, |RM w|)
  have hRM_le (w : Equiv.Perm (Fin r)) : RM w ≤ R₁ :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun w => |RM w|)
      (fun w _ => abs_nonneg _) (Finset.mem_univ w)).trans (le_max_right _ _))
  obtain ⟨hSo, hSne⟩ := isOpen_kpEisensteinConvergenceSet_inter_regular l R₁
  have hF := isFlatBorelFamily_flatBorelFamily (kpNumberFieldAdelicProjection D) f
  refine hLmer.eq_of_eqOn_isOpen hRmer hSo hSne ?_ ν hνP (mem_iInter.mpr hνM)
  rintro z ⟨hzconv, hzreg⟩ - -
  rw [ha₀ z (fun i j hij => lt_of_le_of_lt (le_max_left _ _) (hzreg i j hij)) _ hF]
  have hexp := (kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily D c hOpen hπ
    (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)) σ
    (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
    haar hhaar hω hl hf hF hzconv g).2
  refine hexp.trans (Finset.sum_congr rfl fun w _ => ?_)
  exact hRM w z (fun i j hij => lt_of_le_of_lt (hRM_le w) (hzreg i j hij)) _ hF g t₀
    (exists_isBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g)).choose_spec

/-- The continued Borel constant-term formula for archimedean compact-finite sections
of the Kazhdan–Patterson cover. -/
theorem kpCoverKFiniteConstantTerm : KPCoverKFiniteConstantTermStatement.{u} :=
  kpCoverKFiniteConstantTermStatement_of_eisensteinInstance
    (kpCoverEisensteinInstance_of_cover coverEisensteinTheorem)

end Langlands.KazhdanPatterson
