import Langlands.Global.AdelicL2FiniteSumStatement
import Langlands.Representation.Unitary.CompactIsometricAverage
import Langlands.Shimura.PEL.HarrisKottwitzFiniteIntegratedAction

/-! # Averaging finite levels on the Harris automorphic Hilbert space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open KottwitzGlobal Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.HarishChandraSchwartz
  Langlands.TraceFormula
open Langlands.HarmonicAnalysis (SchwartzBruhat)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "s" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "Ga" => AdelicGroupPoints ℚ G
local notation "Gf" => (s).FiniteAdelicPoints
local notation "L₂" => Lp ℂ 2 (canonicalMeasure ℚ G)

local instance levelAverageFiniteMeasurableSpace : MeasurableSpace Gf := borel _
local instance levelAverageFiniteBorelSpace : BorelSpace Gf := ⟨rfl⟩
local instance levelAverageSubgroupMeasurableSpace (K : CompactOpenLevel Gf) :
    MeasurableSpace K.subgroup := borel _
local instance levelAverageSubgroupBorelSpace (K : CompactOpenLevel Gf) :
    BorelSpace K.subgroup := ⟨rfl⟩
local instance levelAverageCompactSubgroup (K : CompactOpenLevel Gf) : CompactSpace K.subgroup :=
  isCompact_iff_compactSpace.mp K.isCompact
local instance levelAverageSecondCountableSubgroup [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) :
    SecondCountableTopology K.subgroup :=
  TopologicalSpace.Subtype.secondCountableTopology (K.subgroup : Set Gf)

private abbrev levelAction (hG : IsConnectedReductive G) (K : CompactOpenLevel Gf) :
    K.subgroup →* (L₂ →L[ℂ] L₂) :=
  (D.harrisFiniteRightAction hG).comp K.subgroup.subtype

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem levelAction_norm (hG : IsConnectedReductive G) (K : CompactOpenLevel Gf)
    (k : K.subgroup) (x : L₂) : ‖D.levelAction hG K k x‖ = ‖x‖ :=
  D.norm_harrisFiniteRightAction hG k.val x

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem levelAction_continuous (hG : IsConnectedReductive G) (K : CompactOpenLevel Gf)
    (x : L₂) : Continuous fun k => D.levelAction hG K k x :=
  (D.continuous_harrisFiniteRightAction hG x).comp continuous_subtype_val

/-- Averaging the actual finite right action over a compact open level with Haar
probability measure gives the projection onto its fixed vectors. -/
def harrisFiniteLevelAverage (hG : IsConnectedReductive G) [SecondCountableTopology Gf]
    (K : CompactOpenLevel Gf) : L₂ →L[ℂ] L₂ :=
  compactIsometricAverage K.subgroup (D.levelAction hG K) (D.levelAction_norm hG K)
    (D.levelAction_continuous hG K)

omit [IsScalarTower E F A] in
theorem harrisFiniteLevelAverage_mem_fixed (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (k : K.subgroup) (x : L₂) :
    D.harrisFiniteRightAction hG k.val (D.harrisFiniteLevelAverage hG K x) =
      D.harrisFiniteLevelAverage hG K x :=
  compactIsometricAverage_fixed K.subgroup (D.levelAction hG K) (D.levelAction_norm hG K)
    (D.levelAction_continuous hG K) k x

omit [IsScalarTower E F A] in
theorem harrisFiniteLevelAverage_eq_self_of_fixed (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (x : L₂)
    (hx : ∀ k : K.subgroup, D.harrisFiniteRightAction hG k.val x = x) :
    D.harrisFiniteLevelAverage hG K x = x :=
  compactIsometricAverage_eq_self K.subgroup (D.levelAction hG K) (D.levelAction_norm hG K)
    (D.levelAction_continuous hG K) x hx

omit [IsScalarTower E F A] in
theorem harrisFiniteLevelAverage_mem_of_invariant (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (V : Submodule ℂ L₂)
    (hc : IsClosed (V : Set L₂)) (hV : ∀ g x, x ∈ V → D.harrisFiniteRightAction hG g x ∈ V)
    (x : L₂) (hx : x ∈ V) : D.harrisFiniteLevelAverage hG K x ∈ V := by
  unfold harrisFiniteLevelAverage
  rw [compactIsometricAverage_apply]
  exact (V.restrictScalars ℝ).convex.integral_mem hc
    (Filter.Eventually.of_forall fun k => hV k.val x hx)
    (compactIsometricOrbit_integrable K.subgroup (D.levelAction hG K) (D.levelAction_norm hG K)
      (D.levelAction_continuous hG K) x)

omit [IsScalarTower E F A] in
theorem harrisFiniteLevelAverage_commutes_infinite (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf)
    (a : InfiniteAdelicGroupPoints ℚ G) (x : L₂) :
    canonicalL2BoundedRightAction hG (ofInfinite ℚ G a) (D.harrisFiniteLevelAverage hG K x) =
      D.harrisFiniteLevelAverage hG K (canonicalL2BoundedRightAction hG (ofInfinite ℚ G a) x) := by
  unfold harrisFiniteLevelAverage
  refine compactIsometricAverage_intertwiner K.subgroup
    (D.levelAction hG K) (D.levelAction_norm hG K) (D.levelAction_continuous hG K)
    (D.levelAction hG K) (D.levelAction_norm hG K) (D.levelAction_continuous hG K) _ ?_ x
  intro k v
  exact congrArg (fun T : L₂ →L[ℂ] L₂ => T v)
    (((factors_commute ℚ G a (D.finiteAdelicPointsContinuousEquiv.symm k.val)).map
      (canonicalL2BoundedRightAction hG)).eq)

omit [IsScalarTower E F A] in
theorem harrisFiniteIntegratedAction_comp_levelAverage (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf)
    (mf : Measure Gf) [IsFiniteMeasureOnCompacts mf] [mf.IsMulRightInvariant]
    (χ : Subgroup.center ((s).Points ℝ) →* ℂˣ) (φ : SchwartzBruhat Gf)
    (hφ : IsBiInvariant K.subgroup (φ : Gf → ℂ)) (x : L₂) :
    D.harrisFiniteIntegratedAction hG mf χ φ (D.harrisFiniteLevelAverage hG K x) =
      D.harrisFiniteIntegratedAction hG mf χ φ x := by
  let B := D.harrisFiniteIntegratedAction hG mf χ φ
  let ν : Measure K.subgroup := compactProbabilityHaar K.subgroup
  have hI : Integrable (fun k : K.subgroup => D.levelAction hG K k x) ν :=
    compactIsometricOrbit_integrable K.subgroup (D.levelAction hG K) (D.levelAction_norm hG K)
      (D.levelAction_continuous hG K) x
  unfold harrisFiniteLevelAverage
  rw [compactIsometricAverage_apply]
  calc
    _ = ∫ k, B (D.levelAction hG K k x) ∂ν := (B.integral_comp_comm hI).symm
    _ = ∫ _ : K.subgroup, B x ∂ν :=
      integral_congr_ae (Filter.Eventually.of_forall fun k =>
        D.harrisFiniteIntegratedAction_rightFixed hG mf χ φ K.isCompact hφ k x)
    _ = _ := by simp [ν, B]

omit [IsScalarTower E F A] in
set_option maxHeartbeats 3000000 in
/-- Finite level averaging preserves the simultaneous archimedean compact-finite
and finite adelic smooth vectors. -/
theorem harrisFiniteLevelAverage_mem_finiteSubmodule (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf) (K₀ : Subgroup Ga)
    (x : L₂) (hx : x ∈ canonicalL2FiniteSubmodule hG K₀) :
    D.harrisFiniteLevelAverage hG K x ∈ canonicalL2FiniteSubmodule hG K₀ := by
  let R := canonicalL2RightAction ℚ G centralSplitTorusCharacter hG
  let ρ : Representation ℂ (K₀.comap (ofInfinite ℚ G).toMonoidHom) L₂ :=
    (R.comp (ofInfinite ℚ G).toMonoidHom).comp
    (K₀.comap (ofInfinite ℚ G).toMonoidHom).subtype
  let P := D.harrisFiniteLevelAverage hG K
  let J : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := P.toLinearMap
      isIntertwining' := fun k => LinearMap.ext fun v =>
        (D.harrisFiniteLevelAverage_commutes_infinite hG K k.val v).symm }
  have hfin : FiniteVectors.IsFiniteVector ρ x := hx.1
  let L : Subgroup (FiniteAdelicGroupPoints ℚ G) :=
    K.subgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
  have hLo : IsOpen (L : Set (FiniteAdelicGroupPoints ℚ G)) :=
    K.openSubgroup.isOpen.preimage D.finiteAdelicPointsContinuousEquiv.continuous
  apply (mem_canonicalL2FiniteSubmodule hG K₀ (P x)).mpr
  refine ⟨hfin.map J, L, hLo, ?_⟩
  intro l hl
  let k : K.subgroup := ⟨D.finiteAdelicPointsContinuousEquiv l, hl⟩
  have hk := D.harrisFiniteLevelAverage_mem_fixed hG K k x
  change canonicalL2BoundedRightAction hG (ofFinite ℚ G l) (P x) = P x
  change canonicalL2BoundedRightAction hG (ofFinite ℚ G
    (D.finiteAdelicPointsContinuousEquiv.symm (D.finiteAdelicPointsContinuousEquiv l))) (P x) =
      P x at hk
  rwa [ContinuousMulEquiv.symm_apply_apply] at hk

omit [IsScalarTower E F A] in
/-- The finite vectors at the chosen level are dense in the level-fixed part
of each closed invariant summand. -/
theorem mem_closure_finiteSubmodule_levelFixed (hG : IsConnectedReductive G)
    [SecondCountableTopology Gf] (K : CompactOpenLevel Gf)
    (K₀ : Subgroup Ga) (hK₀ : IsCompact (K₀ : Set Ga)) (V : Submodule ℂ L₂)
    (hVc : IsClosed (V : Set L₂))
    (hVi : ∀ a x, x ∈ V → canonicalL2BoundedRightAction hG a x ∈ V)
    {x : L₂} (hx : x ∈ V)
    (hxf : ∀ k : K.subgroup, D.harrisFiniteRightAction hG k.val x = x) :
    x ∈ closure {y | y ∈ V ⊓ canonicalL2FiniteSubmodule hG K₀ ∧
      ∀ k : K.subgroup, D.harrisFiniteRightAction hG k.val y = y} := by
  let L : Subgroup (FiniteAdelicGroupPoints ℚ G) :=
    K.subgroup.comap D.finiteAdelicPointsContinuousEquiv.toMonoidHom
  have hLo : IsOpen (L : Set (FiniteAdelicGroupPoints ℚ G)) :=
    K.openSubgroup.isOpen.preimage D.finiteAdelicPointsContinuousEquiv.continuous
  have hxL (l : FiniteAdelicGroupPoints ℚ G) (hl : l ∈ L) :
      canonicalL2BoundedRightAction hG (ofFinite ℚ G l) x = x := by
    have hi := hxf ⟨D.finiteAdelicPointsContinuousEquiv l, hl⟩
    change canonicalL2BoundedRightAction hG (ofFinite ℚ G
      (D.finiteAdelicPointsContinuousEquiv.symm (D.finiteAdelicPointsContinuousEquiv l))) x = x at hi
    rwa [ContinuousMulEquiv.symm_apply_apply] at hi
  let S : Set L₂ := {y | y ∈ V ∧ IsCanonicalL2FiniteVector hG K₀ y}
  have hxS : x ∈ closure S := mem_closure_finiteVector_of_fixed hG hK₀ hVc hVi hx hLo hxL
  let P := D.harrisFiniteLevelAverage hG K
  have hP (y : L₂) (hy : y ∈ V) : P y ∈ V :=
    D.harrisFiniteLevelAverage_mem_of_invariant hG K V hVc (fun g z hz => hVi _ z hz) y hy
  have him : P '' S ⊆ {y | y ∈ V ⊓ canonicalL2FiniteSubmodule hG K₀ ∧
      ∀ k : K.subgroup, D.harrisFiniteRightAction hG k.val y = y} := by
    rintro _ ⟨y, ⟨hyV, hyF⟩, rfl⟩
    exact ⟨⟨hP y hyV, D.harrisFiniteLevelAverage_mem_finiteSubmodule hG K K₀ y
        ((mem_canonicalL2FiniteSubmodule hG K₀ y).mpr hyF)⟩,
      fun k => D.harrisFiniteLevelAverage_mem_fixed hG K k y⟩
  have hxP := image_closure_subset_closure_image P.continuous (Set.mem_image_of_mem P hxS)
  have hfix : P x = x := D.harrisFiniteLevelAverage_eq_self_of_fixed hG K x hxf
  exact hfix ▸ closure_mono him hxP

end Langlands.Shimura.CentralSimpleUnitaryData
