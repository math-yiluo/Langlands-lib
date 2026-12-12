import Langlands.Analysis.HolomorphicFamilyFiniteRankDerivative
import Langlands.Covering.CentralCoverAutomorphicTranslateSpan
import Langlands.Covering.CentralCoverTorusCenterFinite
import Langlands.Covering.CentralCoverTorusEisensteinReduction
import Langlands.Covering.CentralCoverUniformGrowthTaylor

/-! # Automorphic line jets in uniform moderate growth -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.CentralCover

open Langlands.Analysis Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

private theorem finiteDimensional_span_lineDerivative
    {V : Type*} [AddCommGroup V] [Module ℂ V] [TopologicalSpace V]
    {Ix X : Type*} {n : ℕ} (f : (Fin n → ℂ) → V) (obs : Ix → X → V →L[ℂ] ℂ)
    {B O : Set (Fin n → ℂ)} (hB : IsOpen B) (hBc : IsPreconnected B)
    (hO : IsOpen O) (hne : (B ∩ O).Nonempty)
    (hf : ∀ test : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (f s)) B)
    (hfin : ∀ s ∈ B ∩ O, FiniteDimensional ℂ
      (Submodule.span ℂ (range fun i x => obs i x (f s))))
    {a : ℂ → (Fin n → ℂ)} (ha : Differentiable ℂ a) (h₀ : a 0 ∈ B)
    (m : ℕ) {w : V}
    (hw : ∀ test : V →L[ℂ] ℂ, test w = iteratedDeriv m (fun t => test (f (a t))) 0) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun i x => obs i x w)) := by
  obtain ⟨k, hk⟩ := exists_uniform_finrank_span_of_holomorphic_family
    (fun s i x => obs i x (f s)) hB hBc (fun i x => hf (obs i x)) hO hne hfin
  let U := a ⁻¹' B
  have hU : IsOpen U := hB.preimage ha.continuous
  have h := (holomorphicFamilyFiniteRankDerivative (fun t i x => obs i x (f (a t))) U k
    hU (fun i x => (hf (obs i x)).comp ha.differentiableOn (fun _ ht => ht))
    (fun t ht => hk (a t) ht) m 0 h₀).1
  have hEq : (fun i x => obs i x w) =
      fun i x => iteratedDeriv m (fun t => obs i x (f (a t))) 0 :=
    funext fun i => funext fun x => hw (obs i x)
  rw [hEq]
  exact h

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (σ : rationalSubgroup F G →* E)
  {N d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)
  (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
  (R : ℝ) (L : Subgroup E) (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))

local notation "V" => UniformGrowthFrechetSpace hsmooth hcalc rho π σ hN hrho R L
local notation "value" => UniformGrowthFrechetSpace.toFun hsmooth hcalc rho π σ hN hrho R L
local notation "Auto" => IsCoverAutomorphicFunctionOn hsmooth hcalc π σ.range Kinf rho

/-- Finite linear combinations of line jets of a weakly holomorphic family in a uniform-growth
space are automorphic if the family is automorphic on a nonempty open part of the domain. -/
def CoverAutomorphicLineJetsStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  IsFiniteCentralCovering π → IsFiniteLevelSubgroup π L →
  ∀ (n : ℕ) (f : (Fin n → ℂ) → V) (B O : Set (Fin n → ℂ)),
    IsOpen B → IsPreconnected B → IsOpen O → (B ∩ O).Nonempty →
    (∀ test : V →L[ℂ] ℂ, DifferentiableOn ℂ (fun s => test (f s)) B) →
    (∀ s ∈ B ∩ O, Auto (value (f s))) →
    ∀ s ∈ B, ∀ (dir : Fin n → ℂ) (m : ℕ) (b : ℕ → ℂ),
      ∃ w : V, Auto (value w) ∧ ∀ test : V →L[ℂ] ℂ,
        test w = ∑ i ∈ Finset.range m, b i * iteratedDeriv i
          (fun t : ℂ => test (f (s + t • dir))) 0

set_option maxHeartbeats 1500000 in
theorem coverAutomorphicLineJets :
    CoverAutomorphicLineJetsStatement (π := π) σ hsmooth hcalc rho hN hrho R L Kinf := by
  intro hπ hL n f B O hB hBc hO hne hf hAuto s hs dir m b
  classical
  let a (t : ℂ) : Fin n → ℂ := s + t • dir
  have ha : Differentiable ℂ a := (differentiable_const s).add (differentiable_id.smul_const dir)
  let U := a ⁻¹' B
  have hU : IsOpen U := hB.preimage ha.continuous
  have h₀ : a 0 ∈ B := by simpa [a] using hs
  have hLine (test : V →L[ℂ] ℂ) : DifferentiableOn ℂ (fun t => test (f (a t))) U :=
    (hf test).comp ha.differentiableOn (fun _ ht => ht)
  choose jet hJet using fun i =>
    coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL U
      (fun t => f (a t)) hU hLine i 0 h₀
  let smooth := UniformGrowthFrechetSpace.isSmoothFunction_toFun hcalc rho σ hN hrho R L hL
  let ev := evalCLM hsmooth hcalc rho π σ hN hrho R L
  let transObs (k : infiniteSubgroupPreimage π Kinf) (x : E) := ev (x * k)
  have hTrans (w : V) (k : infiniteSubgroupPreimage π Kinf) (x : E) :
      transObs k x w = value w (x * k) := evalCLM_apply hsmooth hcalc rho π σ hN hrho R L _ _
  choose centerObs hCenter using fun (z : AdelicEnvelopingCenter F G hsmooth) (x : E) =>
    UniformGrowthFrechetSpace.exists_coverEnvelopingValueCLM hcalc rho σ hN hrho R L hπ hL z.val x
  have hTransFamily (w : V) : (fun k x => transObs k x w) =
      fun (k : infiniteSubgroupPreimage π Kinf) x => value w (x * k) := by
    funext k x
    exact hTrans w k x
  have hCenterFamily (w : V) : (fun z x => centerObs z x w) =
      fun z => coverEnvelopingValue hcalc (smooth w) z.val := by
    funext z x
    exact hCenter z x w
  have hAutJet (i : ℕ) : Auto (value (jet i)) := by
    have hK : IsInfiniteSubgroupFinite π Kinf (value (jet i)) := by
      rw [IsInfiniteSubgroupFinite, ← hTransFamily]
      apply finiteDimensional_span_lineDerivative f transObs hB hBc hO hne hf ?_ ha h₀ i (hJet i)
      intro t ht
      rw [hTransFamily]
      exact (hAuto t ht).2.2.1
    have hZ : IsCenterFinite hsmooth hcalc π (value (jet i)) := by
      rw [isCenterFinite_iff_finiteDimensional_span_coverEnvelopingValue hcalc hπ (smooth (jet i)),
        ← hCenterFamily]
      apply finiteDimensional_span_lineDerivative f centerObs hB hBc hO hne hf ?_ ha h₀ i (hJet i)
      intro t ht
      rw [hCenterFamily]
      exact (isCenterFinite_iff_finiteDimensional_span_coverEnvelopingValue hcalc hπ (smooth (f t))).mp
        (hAuto t ht).2.2.2.1
    have hBasic := UniformGrowthFrechetSpace.isCoverSmoothAutomorphicFunctionOn_toFun hcalc
      rho σ hN hrho R L hL (jet i) hZ
    exact ⟨hBasic.1, hBasic.2.1, hK, hZ, hBasic.2.2.2⟩
  let readValue : V →ₗ[ℂ] (E → ℂ) := ⟨⟨value, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨∑ i ∈ Finset.range m, b i • jet i, ?_, ?_⟩
  · change readValue _ ∈ coverAutomorphicFunctionsOn hπ rho hN hsmooth hcalc σ.range Kinf
    rw [map_sum]
    exact Submodule.sum_mem _ (fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (hAutJet i))
  · intro test
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hJet i]; rfl

end Langlands.Covering.CentralCover
