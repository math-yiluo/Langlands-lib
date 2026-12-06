import Langlands.Shimura.PEL.HarrisTaylorCMFullOriginCochain
import Langlands.Shimura.PEL.HarrisTaylorCMFullCochainSlices
import Langlands.Analysis.ConvexCoverCechExact

/-! # The norm-one slices of the origin alternating map -/

noncomputable section

open NumberField _root_.Algebra Filter
open scoped Classical ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open AlgebraInvolution Langlands.Analysis Langlands.Archimedean
  Langlands.Cohomology.CompactScalarExtensionMap Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  (U : SmallCMLevel D)
  {K W : Type} [Field K] [NumberField K] [Algebra K ℂ] [AddCommGroup W] [Module K W]
  [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "n" => r + 1
local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U (cmHarrisComplexCoefficientAction D ρ))
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "RF" => harrisUnitaryLieRealForm n I d
local notation "î" => harrisUnitaryLieModelInclusion n I d
local notation "p" => D.actualUnitaryPairProjection C (Nat.succ_pos r)
local notation "ι" => D.actualUnitaryPairInclusion C
local notation "e" => cmHarrisCoefficientCoordinates K W
local notation "θ" => cmHarrisFullCoefficientFrameAction D C ρ
local notation "ρℝ" => cmHarrisRealCoefficientRep D C ρ
local notation "ρc" => cmHarrisUnitaryCoefficientRep D C ρ
local notation "ξc" => cmHarrisUnitaryCoefficientLie D C ρ
local notation "hξ" => isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ
local notation "Δ" => (⊥ : Subgroup G¹)
local notation "Kc" => harrisUnitaryCompact n I d
local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "Qs" => harrisUnitarySmoothQuotient n I d Δ
local notation "ρQ" => (harrisUnitarySmoothCompactAction n I d Δ).tprod ((ρc).comp (Kc).subtype)
local notation "πQ" => lieTensorRepresentation (harrisUnitarySmoothLieAction Δ) ξc
local notation "V" => (Fin r → ℂ)
local notation "Vc" => (CoefficientIndex K W → ℂ)
local notation "Ball" => harrisNegativeBallSet r
local notation "o" => harrisBallOrigin r

local instance cmHarrisFullOriginSliceFintypeEmb : Fintype I := Fintype.ofFinite I

private local instance : LieRing (Module.End ℂ (Qs ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := Qs ⊗[ℂ] Wℂ))

omit [IsCMField F] [Module.Finite ℚ A] in
theorem cmHarrisFullActualLieProjection_inclusion (X : 𝔤¹) :
    (p).lieHom ((ι).lieHom X) = X := by
  change harrisUnitaryLieProjection n I
    (D.complexLieChartEquiv C ((D.complexLieChartEquiv C).symm
      (harrisUnitaryLieInclusion n I X))) = X
  rw [LieEquiv.apply_symm_apply, harrisUnitaryLieProjection_inclusion]

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem frameAction_inv_apply (t : Gℝ) (u : Vc) : θ t⁻¹ (θ t u) = u := by
  change e (ρℝ t⁻¹ ((e).symm (e (ρℝ t ((e).symm u))))) = u
  rw [LinearEquiv.symm_apply_apply, ← Module.End.mul_apply, ← _root_.map_mul, inv_mul_cancel,
    _root_.map_one, Module.End.one_apply, LinearEquiv.apply_symm_apply]

/-- Twisted evaluations at all real frames and finite points determine the coefficient tensor. -/
theorem cmHarrisFullTwistedTensorEval_ext {u v : S ⊗[ℂ] Wℂ}
    (h : ∀ t g, cmHarrisFullTwistedTensorEval D U C ρ t g u =
      cmHarrisFullTwistedTensorEval D U C ρ t g v) : u = v := by
  apply cmHarrisFullTensorEval_injective D U
  funext x
  have hx := h (chart x.1) x.2
  change e (ρℝ (chart x.1) (cmHarrisFullTensorEval D U
      (cmHarrisRealPoint D C (chart x.1), x.2) u)) =
    e (ρℝ (chart x.1) (cmHarrisFullTensorEval D U
      (cmHarrisRealPoint D C (chart x.1), x.2) v)) at hx
  rw [cmHarrisRealPoint_chart] at hx
  apply (e).injective
  have he (z : Wℂ) : θ (chart x.1) (e z) = e (ρℝ (chart x.1) z) := by
    change e (ρℝ (chart x.1) ((e).symm (e z))) = _
    rw [LinearEquiv.symm_apply_apply]
  apply (Function.LeftInverse.injective (frameAction_inv_apply D C ρ (chart x.1)))
  simpa only [he] using hx

/-- Norm-one slice restrictions at all frames and finite points determine the tensor. -/
theorem cmHarrisFullSliceTensor_ext {u v : S ⊗[ℂ] Wℂ}
    (h : ∀ t g, (cmHarrisFullSliceTensor D C U ρ t g).1 u =
      (cmHarrisFullSliceTensor D C U ρ t g).1 v) : u = v := by
  apply cmHarrisFullTwistedTensorEval_ext D C U ρ
  intro t g
  have he (z : S ⊗[ℂ] Wℂ) := cmHarrisFullSliceTensor_twistedEval D C U ρ t g (1 : G¹) z
  simp only [_root_.map_one, mul_one] at he
  rw [← he u, ← he v, h t g]

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem mem_harrisInvariantForms_bot {q : ℕ} {a : V → V [⋀^Fin q]→L[ℝ] Vc}
    (ha : ContDiffOn ℝ ∞ a Ball) :
    a ∈ harrisInvariantForms Δ ρc e q := by
  refine ⟨ha, fun δ z hz Y => ?_⟩
  have hδ : δ.val = 1 := δ.2
  have hmap (z' : V) (hz' : z' ∈ Ball) : harrisBallMap (1 : G¹) z' = z' :=
    congrArg Subtype.val (one_smul G¹ (⟨z', hz'⟩ : HarrisNegativeBall r))
  have he : harrisBallMap (1 : G¹) =ᶠ[nhds z] id := by
    filter_upwards [(isOpen_harrisNegativeBallSet r).mem_nhds hz] with z' hz'
    exact hmap z' hz'
  rw [hδ, _root_.map_one, Module.End.one_apply, hmap z hz, he.fderiv_eq, fderiv_id]
  rfl

/-- A fixed norm-one slice of a global form, with the coefficient action of its frame removed. -/
def cmHarrisFullUntwistedSectionSlice {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) :
    harrisInvariantForms Δ ρc e q :=
  let L := (θ t⁻¹).restrictScalars ℝ
  ⟨fun z => L.compContinuousAlternatingMap (cmHarrisFullSectionSlice D C U ρ s t g z),
    mem_harrisInvariantForms_bot D C ρ
      ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ V Vc Vc (Fin q) L).contDiff.comp_contDiffOn
        (contDiffOn_cmHarrisFullSectionSlice D C U ρ s t g))⟩

/-- Restriction of the origin alternating map to a norm-one slice is the cochain of the
untwisted section on that slice. -/
theorem cmHarrisFullOriginAlternating_slice {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) :
    cmHarrisFullSliceAlternating D C U ρ t g q (cmHarrisFullOriginAlternating D C U ρ s) =
      harrisFormCochain Δ e hξ q (cmHarrisFullUntwistedSectionSlice D C U ρ s t g) := by
  refine (RF).alternating_ext (N' := Qs ⊗[ℂ] Wℂ) fun Y => ?_
  refine harrisUnitaryTensorToInduced_ext hξ fun h => ?_
  apply (e).injective
  apply (Function.LeftInverse.injective (frameAction_inv_apply D C ρ t))
  have hY : (fun i => (RF).incl (Y i)) = fun i => î (Y i) := rfl
  rw [hY, cmHarrisFullSliceAlternating_apply, cmHarrisFullSliceTensor_twistedEval,
    cmHarrisFullOriginAlternating_twistedEval, harrisUnitaryTensorToInduced_harrisFormCochain_incl]
  simp only [cmHarrisFullActualLieProjection_inclusion, harrisFrameCochain_apply_incl, one_smul,
    LinearEquiv.apply_symm_apply]
  simp only [cmHarrisFullUntwistedSectionSlice, ContinuousLinearMap.compContinuousAlternatingMap_coe,
    Function.comp_apply, ContinuousLinearMap.coe_restrictScalars']
  have hcancel (u : Vc) : θ t (θ t⁻¹ u) = u := by
    simpa only [inv_inv] using frameAction_inv_apply D C ρ t⁻¹ u
  let bh := harrisPositiveSimilitudeEquiv n I d (1, h)
  have hb : bh.val = j h := by
    simp only [bh, harrisPositiveSimilitudeEquiv_apply, Subgroup.coe_one, _root_.map_one, one_mul]
  have hp : harrisPositiveUnitaryProjection bh = h :=
    congrArg Prod.snd ((harrisPositiveSimilitudeEquiv n I d).symm_apply_apply ((1 : Units.posSubgroup ℝ), h))
  rw [hcancel, cmHarrisFullSectionSlice_apply, cmHarrisFullSectionSlice_apply, ← hb,
    cmHarrisFullSectionAt_frame, hp]

/-- The origin alternating map is relative on every norm-one slice. -/
theorem cmHarrisFullOriginAlternating_slice_mem {q : ℕ} (s : (Ω).X q) (t : Gℝ) (g : Gf) :
    cmHarrisFullSliceAlternating D C U ρ t g q (cmHarrisFullOriginAlternating D C U ρ s) ∈
      (Q).cochains ρQ πQ q := by
  rw [cmHarrisFullOriginAlternating_slice]
  let a := cmHarrisFullUntwistedSectionSlice D C U ρ s t g
  change harrisFormCochain Δ e hξ q a ∈ _
  have hd : formDerivative (U := Ball) a.1 ∈ harrisInvariantForms Δ ρc e (q + 1) :=
    mem_harrisInvariantForms_bot D C ρ
      ((contDiffOn_extDeriv (isOpen_harrisNegativeBallSet r) a.2.1).congr
        fun z hz => by rw [formDerivative, Set.indicator_of_mem hz])
  refine ⟨mem_relativeCochains_of_differential _ _
    (fun Y i hi => harrisFormCochain_eq_zero_of_mem hξ a Y i hi) (fun Y hY => ?_),
    fun k Y => harrisFormCochain_ad hξ a k.2 Y⟩
  rw [chevalleyEilenbergDifferential_harrisFormCochain hξ a hd]
  exact harrisFormCochain_eq_zero_of_mem hξ ⟨_, hd⟩ Y 0 hY

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
