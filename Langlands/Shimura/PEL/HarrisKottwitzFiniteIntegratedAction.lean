import Langlands.Shimura.PEL.HarrisKottwitzFiniteScaleTwist
import Langlands.Shimura.PEL.HarrisKottwitzProductIntegratedAction
import Langlands.TraceFormula.AdelicFactorizationLocalControl

/-! # The finite integrated action on the Harris automorphic Hilbert space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
  Langlands.GroupScheme Langlands.HarishChandraSchwartz Langlands.TraceFormula
open Langlands.HarmonicAnalysis (SchwartzBruhat)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Gf" => (s).FiniteAdelicPoints
local notation "G₁" => normOne s
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "Z" => Subgroup.center ((s).Points ℝ)

local instance integratedActionFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance integratedActionFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
theorem norm_harrisFiniteRightAction (hG : IsConnectedReductive G) (g : Gf) (v : L₂) :
    ‖D.harrisFiniteRightAction hG g v‖ = ‖v‖ :=
  L2Factorization.norm_Rb ℚ G hG _ v

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
theorem continuous_harrisFiniteRightAction (hG : IsConnectedReductive G) (v : L₂) :
    Continuous fun g => D.harrisFiniteRightAction hG g v :=
  (L2Factorization.continuous_Rb ℚ G hG v).comp
    ((ofFinite ℚ G).continuous.comp D.finiteAdelicPointsContinuousEquiv.symm.continuous)

omit [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem integrable_finiteWeightedSchwartzBruhat (mf : Measure Gf)
    [IsFiniteMeasureOnCompacts mf] (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf) :
    Integrable (finiteWeightedTest s χ φ) mf :=
  (isLocallyConstant_finiteWeightedTest s χ φ.property.1).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_finiteWeightedTest s χ φ.property.2)

/-- The operator of a finite Schwartz–Bruhat test, with the weight from the real
central character used in the norm-one group coordinates. -/
def harrisFiniteIntegratedAction (hG : IsConnectedReductive G) [hcount : SecondCountableTopology Gf]
    (mf : Measure Gf)
    [IsFiniteMeasureOnCompacts mf] (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf) : L₂ →L[ℂ] L₂ :=
  integratedIsometricAction mf (D.harrisFiniteRightAction hG) (D.norm_harrisFiniteRightAction hG)
    (fun v => (D.continuous_harrisFiniteRightAction hG v).aestronglyMeasurable)
    (finiteWeightedTest s χ φ) (D.integrable_finiteWeightedSchwartzBruhat mf χ φ)

omit [IsScalarTower E F A] in
@[simp]
theorem harrisFiniteIntegratedAction_apply (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (mf : Measure Gf) [IsFiniteMeasureOnCompacts mf]
    (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf) (v : L₂) :
    D.harrisFiniteIntegratedAction hG mf χ φ v =
      ∫ g, finiteWeightedTest s χ φ g • D.harrisFiniteRightAction hG g v ∂mf :=
  rfl

omit [IsScalarTower E F A] in
theorem integrable_harrisFiniteActionIntegrand (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (mf : Measure Gf) [IsFiniteMeasureOnCompacts mf]
    (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf) (v : L₂) :
    Integrable (fun g => finiteWeightedTest s χ φ g • D.harrisFiniteRightAction hG g v) mf :=
  isometricActionIntegrand_integrable mf (D.harrisFiniteRightAction hG)
    (D.norm_harrisFiniteRightAction hG)
    (fun x => (D.continuous_harrisFiniteRightAction hG x).aestronglyMeasurable)
    (finiteWeightedTest s χ φ) (D.integrable_finiteWeightedSchwartzBruhat mf χ φ) v

omit [IsScalarTower E F A] in
/-- Finite integration preserves a closed subspace invariant under finite translations. -/
theorem harrisFiniteIntegratedAction_mem_of_invariant (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (mf : Measure Gf) [IsFiniteMeasureOnCompacts mf]
    (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf)
    (V : Submodule ℂ L₂) (hc : IsClosed (V : Set L₂))
    (hV : ∀ g x, x ∈ V → D.harrisFiniteRightAction hG g x ∈ V)
    (v : L₂) (hv : v ∈ V) : D.harrisFiniteIntegratedAction hG mf χ φ v ∈ V := by
  rw [harrisFiniteIntegratedAction_apply, ← hc.submodule_topologicalClosure_eq,
    ← Submodule.orthogonal_orthogonal_eq_closure]
  intro y hy
  have hz (g : Gf) : inner ℂ y
      (finiteWeightedTest s χ φ g • D.harrisFiniteRightAction hG g v) = 0 := by
    rw [inner_smul_right, (Submodule.mem_orthogonal' V y).mp hy _ (hV g v hv), mul_zero]
  change inner ℂ y
    (∫ g, finiteWeightedTest s χ φ g • D.harrisFiniteRightAction hG g v ∂mf) = 0
  rw [← integral_inner (D.integrable_harrisFiniteActionIntegrand hG mf χ φ v)]
  simp only [hz, integral_zero]

omit [IsScalarTower E F A] in
/-- Finite integration commutes with the real norm-one action. -/
theorem harrisFiniteIntegratedAction_commutes_real (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (mf : Measure Gf) [IsFiniteMeasureOnCompacts mf]
    (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf) (u : G₁) :
    Commute (D.harrisNormOneRightAction hG u) (D.harrisFiniteIntegratedAction hG mf χ φ) := by
  let R := D.harrisNormOneRightAction hG u
  let b := D.harrisFiniteRightAction hG
  let w := finiteWeightedTest s χ φ
  apply ContinuousLinearMap.ext
  intro v
  change R (D.harrisFiniteIntegratedAction hG mf χ φ v) =
    D.harrisFiniteIntegratedAction hG mf χ φ (R v)
  rw [harrisFiniteIntegratedAction_apply, harrisFiniteIntegratedAction_apply,
    ← R.integral_comp_comm (D.integrable_harrisFiniteActionIntegrand hG mf χ φ v)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  have hg : Commute R (b g) :=
    (factors_commute ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm u.val)
      (D.finiteAdelicPointsContinuousEquiv.symm g)).map (canonicalL2BoundedRightAction hG)
  change R (w g • b g v) = w g • b g (R v)
  rw [map_smul]
  exact congrArg (fun T : L₂ →L[ℂ] L₂ => w g • T v) hg.eq

omit [IsScalarTower E F A] in
/-- A compact-level bi-invariant test sends every vector into the level-fixed subspace. -/
theorem harrisFiniteIntegratedAction_leftFixed (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (mf : Measure Gf) [IsFiniteMeasureOnCompacts mf]
    [mf.IsMulLeftInvariant] (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf)
    {K : Subgroup Gf} (hK : IsCompact (K : Set Gf)) (hφ : IsBiInvariant K (φ : Gf → ℂ))
    (k : K) (v : L₂) :
    D.harrisFiniteRightAction hG k.val (D.harrisFiniteIntegratedAction hG mf χ φ v) =
      D.harrisFiniteIntegratedAction hG mf χ φ v := by
  have hw := isBiInvariant_finiteWeightedTest s χ hK hφ
  exact integratedIsometricAction_leftFixed mf (D.harrisFiniteRightAction hG)
    (D.norm_harrisFiniteRightAction hG)
    (fun x => (D.continuous_harrisFiniteRightAction hG x).aestronglyMeasurable)
    (finiteWeightedTest s χ φ) (D.integrable_finiteWeightedSchwartzBruhat mf χ φ) k.val
    (fun g => by simpa only [mul_one] using hw k.val k.prop 1 K.one_mem g) v

omit [IsScalarTower E F A] in
/-- The finite operator is unchanged by precomposition with any level translation. -/
theorem harrisFiniteIntegratedAction_rightFixed (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (mf : Measure Gf) [IsFiniteMeasureOnCompacts mf]
    [mf.IsMulRightInvariant] (χ : Z →* ℂˣ) (φ : SchwartzBruhat Gf)
    {K : Subgroup Gf} (hK : IsCompact (K : Set Gf)) (hφ : IsBiInvariant K (φ : Gf → ℂ))
    (k : K) (v : L₂) :
    D.harrisFiniteIntegratedAction hG mf χ φ (D.harrisFiniteRightAction hG k.val v) =
      D.harrisFiniteIntegratedAction hG mf χ φ v := by
  let b := D.harrisFiniteRightAction hG
  let w := finiteWeightedTest s χ φ
  have hw := isBiInvariant_finiteWeightedTest s χ hK hφ
  have hright (g : Gf) : w (g * k.val) = w g := by
    simpa only [one_mul] using hw 1 K.one_mem k.val k.prop g
  rw [harrisFiniteIntegratedAction_apply, harrisFiniteIntegratedAction_apply]
  change (∫ g, w g • b g (b k.val v) ∂mf) = ∫ g, w g • b g v ∂mf
  calc
    _ = ∫ g, w (g * k.val) • b (g * k.val) v ∂mf := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun g => by simp only [hright, map_mul, mul_apply_eq_comp]
    _ = _ := integral_mul_right_eq_self (fun g => w g • b g v) k.val

end Langlands.Shimura.CentralSimpleUnitaryData
