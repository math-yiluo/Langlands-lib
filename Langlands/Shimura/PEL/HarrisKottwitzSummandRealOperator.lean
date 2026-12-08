import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisKottwitzLevelEndomorphismLift
import Langlands.TraceFormula.IsotypicTrace.RestrictAction

/-! # The real integrated action on an automorphic Hilbert summand -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8192

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal KottwitzReal Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.HarishChandraSchwartz
  Langlands.TraceFormula.IsotypicTrace
open LevelHecke

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "G₁" => normOne s
local notation "Z" => Subgroup.center ((s).Points ℝ)
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

local instance summandRealFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance summandRealFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩

variable {hG : IsConnectedReductive D.rationalGroupScheme}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
/-- The real norm-one action restricted to an invariant automorphic summand. -/
def harrisSummandNormOneAction
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V) :
    G₁ →* (V →L[ℂ] V) :=
  restrictAction (D.harrisNormOneRightAction hG) V (fun _ x hx => hVi _ x hx)

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
@[simp] theorem harrisSummandNormOneAction_coe
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (g : G₁) (x : V) :
    (D.harrisSummandNormOneAction hVi g x).val = D.harrisNormOneRightAction hG g x.val := rfl

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem harrisSummandNormOneAction_norm
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (g : G₁) (x : V) : ‖D.harrisSummandNormOneAction hVi g x‖ = ‖x‖ :=
  norm_canonicalL2RightAction hG _ x.val

omit [IsScalarTower E F A] in
private theorem continuous_harrisSummandNormOneAction_orbit
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V) (x : V) :
    Continuous fun g : G₁ => D.harrisSummandNormOneAction hVi g x := by
  apply continuous_induced_rng.mpr
  exact (continuous_canonicalL2RightAction_orbit hG x.val).comp
    ((ofInfinite ℚ G).continuous.comp
      (D.infiniteAdelicPointsContinuousEquiv.symm.continuous.comp continuous_subtype_val))

omit [IsScalarTower E F A] in
private theorem harrisRealTest_integrable (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr]
    {χ : Z →* ℂˣ} (f : TestFunction s χ) : Integrable (fun g : G₁ => f.toFun g.val) mr := by
  let : T2Space G₁ := t2Space_normOne s
  have hf : Continuous (fun g : G₁ => f.toFun g.val) :=
    (continuous_of_isSmoothReal s f.smooth).comp continuous_subtype_val
  exact hf.integrable_of_hasCompactSupport f.compact

omit [IsScalarTower E F A] in
/-- The compactly supported real test has an integrable weighted orbit in an
invariant summand. -/
theorem integrable_harrisSummandNormOneOrbit
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr] {χ : Z →* ℂˣ} (f : TestFunction s χ)
    (x : V) : Integrable (fun g : G₁ => f.toFun g.val • D.harrisSummandNormOneAction hVi g x) mr :=
  isometricActionIntegrand_integrable mr (D.harrisSummandNormOneAction hVi)
    (D.harrisSummandNormOneAction_norm hVi)
    (fun y => (D.continuous_harrisSummandNormOneAction_orbit hVi y).aestronglyMeasurable)
    _ (D.harrisRealTest_integrable mr f) x

omit [IsScalarTower E F A] in
/-- The bounded integrated real action on the invariant summand. -/
def harrisSummandRealOperator (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr] {χ : Z →* ℂˣ} (f : TestFunction s χ) :
    V →L[ℂ] V := by
  let : CompleteSpace V := hVc.completeSpace_coe
  exact integratedIsometricAction mr (D.harrisSummandNormOneAction hVi)
    (D.harrisSummandNormOneAction_norm hVi)
    (fun y => (D.continuous_harrisSummandNormOneAction_orbit hVi y).aestronglyMeasurable)
    _ (D.harrisRealTest_integrable mr f)

omit [IsScalarTower E F A] in
theorem harrisSummandRealOperator_apply (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG a x ∈ V)
    (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr] {χ : Z →* ℂˣ} (f : TestFunction s χ) (x : V) :
    D.harrisSummandRealOperator hVc hVi mr f x =
      ∫ g : G₁, f.toFun g.val • D.harrisSummandNormOneAction hVi g x ∂mr := rfl

omit [IsScalarTower E F A] in
/-- The two integrated factors on a closed invariant summand commute. -/
theorem harrisSummandRealOperator_commutes_levelOperator
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (χ : Z →* ℂˣ)
    (mf : Measure Gf) [mf.IsHaarMeasure] (a : LevelHeckeAlgebra ℂ K.subgroup)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ g : Ga, ∀ x ∈ V, canonicalL2BoundedRightAction hG g x ∈ V)
    (mr : Measure G₁) [IsFiniteMeasureOnCompacts mr] (f : TestFunction s χ) :
    Commute (D.harrisSummandRealOperator hVc hVi mr f)
      (D.harrisSummandLevelOperator K χ mf a hVc hVi) := by
  let : CompleteSpace V := hVc.completeSpace_coe
  let B₀ := D.harrisSummandLevelOperator K χ mf a hVc hVi
  let R := D.harrisSummandNormOneAction hVi
  let A₀ := D.harrisSummandRealOperator hVc hVi mr f
  apply ContinuousLinearMap.ext
  intro x
  change A₀ (B₀ x) = B₀ (A₀ x)
  rw [harrisSummandRealOperator_apply, harrisSummandRealOperator_apply,
    ← B₀.integral_comp_comm (D.integrable_harrisSummandNormOneOrbit hVi mr f x)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro g
  change f.toFun g.val • R g (B₀ x) = B₀ (f.toFun g.val • R g x)
  rw [map_smul]
  apply congrArg (fun y : V => f.toFun g.val • y)
  apply Subtype.ext
  exact congrArg (fun S : L₂ →L[ℂ] L₂ => S x.val)
    (D.harrisFiniteIntegratedAction_commutes_real hG mf χ (toSchwartzBruhat K a) g).eq

end Langlands.Shimura.CentralSimpleUnitaryData
