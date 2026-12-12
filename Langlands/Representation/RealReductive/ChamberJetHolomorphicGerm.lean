import Langlands.Analysis.HolomorphicRealAnalyticGerm
import Langlands.Representation.RealReductive.ChamberLogarithmicSystem
import Langlands.Representation.RealReductive.CompactTranslateAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Holomorphic germs of the chamber jets at real split points -/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Analysis Langlands.LinearLieGroup

universe u v w x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) {f : G → ℂ}

local instance jetGermNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance jetGermNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance jetGermExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

variable (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
  (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
  (hK : IsKBifiniteFunction R f)

include hf hR hz hK

theorem analyticAt_compactTranslate_splitPartExp (q : compactTranslateSpace R f) (H : P.splitPart) :
    AnalyticAt ℝ (fun T => (q : G → ℂ) (P.splitPartExp T : G)) H := by
  have ha := analyticAt_compactTranslate_mul_exp hR hf hz hK q
    (P.splitPartExp H : G) P.splitLieMap
  have h := ha.comp_of_eq (analyticAt_id.sub analyticAt_const : AnalyticAt ℝ
    (fun T : P.splitPart => T - H) H) (sub_self H)
  convert h using 1
  funext T
  change (q : G → ℂ) (P.splitPartExp T : G) =
    (q : G → ℂ) ((P.splitPartExp H : G) * (P.splitPartExp (T - H) : G))
  rw [← Subgroup.coe_mul, ← P.splitPartExp_add, show H + (T - H) = T by abel]

/-- Every split jet is real analytic on the entire real split space. -/
theorem analyticOnNhd_chamberSplitJet {K : Type*} (b : Module.Basis K ℝ P.splitPart)
    (a : K →₀ ℕ) (q : compactTranslateSpace R f) :
    AnalyticOnNhd ℝ (P.chamberSplitJet hf b a q) univ := by
  have hstep (i : K) (m : K →₀ ℕ)
      (hm : AnalyticOnNhd ℝ (P.chamberSplitJet hf b m q) univ) :
      AnalyticOnNhd ℝ (P.chamberSplitJet hf b (Finsupp.single i 1 + m) q) univ := by
    have heq : P.chamberSplitJet hf b (Finsupp.single i 1 + m) q =
        fun H => fderiv ℝ (P.chamberSplitJet hf b m q) H (b i) := by
      funext H
      have hc : HasDerivAt (fun t : ℝ => H + t • b i) (b i) 0 := by
        simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul]
          using (((ContinuousLinearMap.id ℝ ℝ).smulRight (b i)).hasFDerivAt.hasDerivAt
            (x := (0 : ℝ))).const_add H
      have hh : HasFDerivAt (P.chamberSplitJet hf b m q)
          (fderiv ℝ (P.chamberSplitJet hf b m q) H) (H + (0 : ℝ) • b i) := by
        simpa only [zero_smul, add_zero] using (hm H (mem_univ H)).differentiableAt.hasFDerivAt
      have hd := hh.comp_hasDerivAt 0 hc
      exact (P.hasDerivAt_chamberSplitJet hf b i m q H).unique hd
    rw [heq]
    intro H hH
    exact ((ContinuousLinearMap.apply ℝ ℂ (b i)).analyticAt _).comp (hm H hH).fderiv
  have hmany (i : K) (m : K →₀ ℕ)
      (hm : AnalyticOnNhd ℝ (P.chamberSplitJet hf b m q) univ) (n : ℕ) :
      AnalyticOnNhd ℝ (P.chamberSplitJet hf b (Finsupp.single i n + m) q) univ := by
    induction n with
    | zero => simpa only [Finsupp.single_zero, zero_add] using hm
    | succ n ih =>
      rw [Finsupp.single_add, add_comm (Finsupp.single i n), add_assoc]
      exact hstep i _ ih
  induction a using Finsupp.induction with
  | zero =>
    intro H _
    rw [show P.chamberSplitJet hf b 0 q = fun T => (q : G → ℂ) (P.splitPartExp T : G)
      from funext (P.chamberSplitJet_zero hf b q)]
    exact P.analyticAt_compactTranslate_splitPartExp hf hR hz hK q H
  | single_add i n m _ _ hm =>
    exact hmany i m hm n

variable (hP : P.IsMinimal) {I : Type w} [Fintype I] (e : Module.Basis I ℝ P.centralSplitRange)
  {J : Type x} [Fintype J] (c : Module.Basis J ℂ (compactTranslateSpace R f))

local notation "Axes" => I ⊕ P.simpleRestrictedRoots
local notation "JetIdx" => BoundedSplitMonomial Axes

theorem analyticAt_chamberLogarithmicJets (N : ℕ) (x : Axes → ℝ) :
    AnalyticAt ℝ (P.chamberLogarithmicJets hP e hf c N) x := by
  let L := (P.chamberLogarithmicCoordinates hP e).symm
  let b := (Pi.basisFun ℝ Axes).map L
  refine analyticAt_pi_iff.mpr fun m => ?_
  exact (P.analyticOnNhd_chamberSplitJet hf hR hz hK b m.1.1 (c m.2)
    (L x) (mem_univ _)).comp (L.toLinearMap.toContinuousLinearMap.analyticAt x)

private theorem exists_chamberJetHolomorphicGerm (N : ℕ) (x : Axes → ℝ) :
    ∃ F : (Axes → ℂ) → JetIdx N × J → ℂ, AnalyticAt ℂ F (fun i => (x i : ℂ)) ∧
      (fun y : Axes → ℝ => F (fun i => (y i : ℂ))) =ᶠ[𝓝 x]
        P.chamberLogarithmicJets hP e hf c N :=
  exists_holomorphic_germ_of_analyticAt_real_pi
    (P.analyticAt_chamberLogarithmicJets hf hR hz hK hP e c N x)

/-- A representative of the holomorphic germ of the bounded logarithmic jets
at a real split point. -/
def chamberJetHolomorphicGerm (N : ℕ) (x : Axes → ℝ) :
    (Axes → ℂ) → JetIdx N × J → ℂ :=
  (P.exists_chamberJetHolomorphicGerm hf hR hz hK hP e c N x).choose

theorem analyticAt_chamberJetHolomorphicGerm (N : ℕ) (x : Axes → ℝ) :
    AnalyticAt ℂ (P.chamberJetHolomorphicGerm hf hR hz hK hP e c N x) (fun i => (x i : ℂ)) :=
  (P.exists_chamberJetHolomorphicGerm hf hR hz hK hP e c N x).choose_spec.1

theorem chamberJetHolomorphicGerm_eventuallyEq (N : ℕ) (x : Axes → ℝ) :
    (fun y : Axes → ℝ => P.chamberJetHolomorphicGerm hf hR hz hK hP e c N x
      (fun i => (y i : ℂ))) =ᶠ[𝓝 x] P.chamberLogarithmicJets hP e hf c N :=
  (P.exists_chamberJetHolomorphicGerm hf hR hz hK hP e c N x).choose_spec.2

end Langlands.RealReductive.ParabolicPair
