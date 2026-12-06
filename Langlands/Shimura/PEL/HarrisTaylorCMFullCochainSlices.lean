import Langlands.Shimura.PEL.HarrisTaylorCMFullTensorEvaluation

/-! # Forms of relative cochains on the Harris CM norm-one slices -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Analysis Langlands.Shimura.Coefficients Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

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
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "P" => D.archimedeanPair C
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "ι" => D.actualUnitaryPairInclusion C
local notation "Δ" => (⊥ : Subgroup G¹)
local notation "Qs" => harrisUnitarySmoothQuotient (r + 1) I d Δ
local notation "𝔤¹" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Kc" => harrisUnitaryCompact (r + 1) I d

local instance cmHarrisFullCochainSliceFintypeEmb : Fintype I := Fintype.ofFinite I

local instance cmHarrisFullLevelFunctionsAddCommGroup : AddCommGroup S :=
  Submodule.addCommGroup _

local instance cmHarrisFullTensorAddCommGroup : AddCommGroup (S ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) (M := S) (N := Wℂ)

local instance cmHarrisFullTensorEndLieRing : LieRing (Module.End ℂ (S ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := S ⊗[ℂ] Wℂ))

local instance cmHarrisFullSliceTensorAddCommGroup : AddCommGroup (Qs ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) (M := Qs) (N := Wℂ)

local instance cmHarrisFullSliceTensorEndLieRing : LieRing (Module.End ℂ (Qs ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := Qs ⊗[ℂ] Wℂ))

/-- The diagonal stabilizer action on fixed-level smooth functions with coefficients. -/
abbrev cmHarrisFullTensorCompactAction :=
  (fixedLevelGroupAction Kf (D.rationalKAction C)
    (D.rationalFiniteAction_rationalKAction C)).tprod (D.coefficientKRepresentation C ρ)

/-- The diagonal Lie action on fixed-level smooth functions with coefficients. -/
abbrev cmHarrisFullTensorLieAction :=
  lieTensorRepresentation (fixedLevelLieAction Kf (D.rationalLie C)
    (D.rationalFiniteAction_rationalLie C)) (D.coefficientLie ρ)

local notation "ρT" => cmHarrisFullTensorCompactAction D C U ρ
local notation "πT" => cmHarrisFullTensorLieAction D C U ρ

/-- Relative cochains for the actual stabilizer, with fixed-level smooth coefficients. -/
abbrev cmHarrisFullRelativeCochains (q : ℕ) := (P).cochains ρT πT q

local notation "ρc" => cmHarrisUnitaryCoefficientRep D C ρ
local notation "ξc" => cmHarrisUnitaryCoefficientLie D C ρ
local notation "ρQ" => (harrisUnitarySmoothCompactAction (r + 1) I d Δ).tprod
  ((ρc).comp (Kc).subtype)
local notation "πQ" => lieTensorRepresentation (harrisUnitarySmoothLieAction Δ) ξc

/-- The tensor of the norm-one slice restriction with the identity on the coefficients. -/
def cmHarrisFullSliceTensor (t : Gℝ) (g : Gf) :
    coefficientIntertwiners (V := S ⊗[ℂ] Wℂ) (W := Qs ⊗[ℂ] Wℂ)
      ((ρT).comp (ι).groupHom) ((πT).comp (ι).lieHom) ρQ πQ := by
  refine ⟨TensorProduct.map (cmHarrisFullSliceRestriction D C U t g) LinearMap.id,
    mem_coefficientIntertwiners.mpr ⟨?_, ?_⟩⟩
  · intro k u
    induction u using TensorProduct.inductionOn with
    | tmul f w =>
      simp only [MonoidHom.comp_apply, cmHarrisFullTensorCompactAction,
        Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.id_apply,
        cmHarrisFullSliceRestriction_compact, coefficientKRepresentation_actualUnitaryPairInclusion,
        Subgroup.coe_subtype]
    | add u v hu hv => simp only [map_add, hu, hv]
  · intro X u
    induction u using TensorProduct.inductionOn with
    | tmul f w =>
      simp only [LieHom.comp_apply, cmHarrisFullTensorLieAction, lieTensorRepresentation_tmul,
        map_add, TensorProduct.map_tmul, LinearMap.id_apply, cmHarrisFullSliceRestriction_lie,
        cmHarrisUnitaryCoefficientLie]
    | add u v hu hv => simp only [map_add, hu, hv]

/-- Restriction of an alternating map to a norm-one slice, on arguments and values. -/
def cmHarrisFullSliceAlternating (t : Gℝ) (g : Gf) (q : ℕ) :
    (D.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] (S ⊗[ℂ] Wℂ)) →ₗ[ℂ]
      (𝔤¹ [⋀^Fin q]→ₗ[ℂ] (Qs ⊗[ℂ] Wℂ)) where
  toFun c := (cmHarrisFullSliceTensor D C U ρ t g).1.compAlternatingMap
    (c.compLinearMap (ι).lieHom.toLinearMap)
  map_add' c c' := AlternatingMap.ext fun x => by
    change (cmHarrisFullSliceTensor D C U ρ t g).1
      (c (fun k => (ι).lieHom (x k)) + c' (fun k => (ι).lieHom (x k))) =
        (cmHarrisFullSliceTensor D C U ρ t g).1 (c fun k => (ι).lieHom (x k)) +
          (cmHarrisFullSliceTensor D C U ρ t g).1 (c' fun k => (ι).lieHom (x k))
    exact map_add _ _ _
  map_smul' a c := AlternatingMap.ext fun x => by
    change (cmHarrisFullSliceTensor D C U ρ t g).1
      (a • c (fun k => (ι).lieHom (x k))) =
        a • (cmHarrisFullSliceTensor D C U ρ t g).1 (c fun k => (ι).lieHom (x k))
    exact map_smul _ _ _

theorem cmHarrisFullSliceAlternating_apply (t : Gℝ) (g : Gf) {q : ℕ}
    (c : D.complexLieAlgebra [⋀^Fin q]→ₗ[ℂ] (S ⊗[ℂ] Wℂ)) (x : Fin q → 𝔤¹) :
    cmHarrisFullSliceAlternating D C U ρ t g q c x =
      (cmHarrisFullSliceTensor D C U ρ t g).1 (c fun k => (ι).lieHom (x k)) :=
  rfl

/-- The slice of a relative cochain is a relative cochain for the norm-one pair. -/
theorem cmHarrisFullSliceAlternating_mem (t : Gℝ) (g : Gf) {q : ℕ}
    (c : cmHarrisFullRelativeCochains D C U ρ q) :
    cmHarrisFullSliceAlternating D C U ρ t g q c.1 ∈ (Q).cochains ρQ πQ q := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp (cmHarrisFullSliceTensor D C U ρ t g).2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x i hi
    rw [cmHarrisFullSliceAlternating_apply, c.2.1.1 _ i ((ι).map_kAlgebra _ hi), map_zero]
  · intro X hX x
    simp only [cmHarrisFullSliceAlternating_apply]
    rw [← hL, LieHom.comp_apply, c.2.1.2 _ ((ι).map_kAlgebra _ hX), map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [← (ι).lieHom.map_lie]
    exact congrArg c.1 (Function.comp_update (ι).lieHom x k ⁅X, x k⁆).symm
  · intro k x
    simp only [cmHarrisFullSliceAlternating_apply, (ι).map_ad]
    exact (congrArg (cmHarrisFullSliceTensor D C U ρ t g).1
      (c.2.2 ((ι).groupHom k) (fun i => (ι).lieHom (x i)))).trans (hK k _)

/-- Slicing commutes with the relative Chevalley–Eilenberg differential. -/
theorem cmHarrisFullSliceAlternating_differential (t : Gℝ) (g : Gf) {q : ℕ}
    (c : cmHarrisFullRelativeCochains D C U ρ q)
    (c' : cmHarrisFullRelativeCochains D C U ρ (q + 1))
    (hd : chevalleyEilenbergDifferential πT q c.1 = ⇑c'.1) :
    chevalleyEilenbergDifferential πQ q (cmHarrisFullSliceAlternating D C U ρ t g q c.1) =
      ⇑(cmHarrisFullSliceAlternating D C U ρ t g (q + 1) c'.1) := by
  have hL := (mem_coefficientIntertwiners.mp (cmHarrisFullSliceTensor D C U ρ t g).2).2
  funext x
  rw [cmHarrisFullSliceAlternating_apply, ← congrFun hd (fun k => (ι).lieHom (x k))]
  simp only [chevalleyEilenbergDifferential_apply, cmHarrisFullSliceAlternating_apply,
    map_add, map_sum, map_zsmul, ← hL, LieHom.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← (ι).lieHom.map_lie]
  exact congrArg (fun y => (-1 : ℤ) ^ (k : ℕ) • (cmHarrisFullSliceTensor D C U ρ t g).1 (c.1 y))
    (Function.comp_update (ι).lieHom (Fin.removeNth k x) l ⁅x l.castSucc, x k⁆)

variable [Module.Finite K W]

local notation "e" => cmHarrisCoefficientCoordinates K W
local notation "Vc" => (CoefficientIndex K W → ℂ)
local notation "Ball" => harrisNegativeBallSet r
local notation "V" => (Fin r → ℂ)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "o" => harrisBallOrigin r
local notation "î" => harrisUnitaryLieModelInclusion (r + 1) I d
local notation "hξ" => isHarrisUnitaryDifferential_cmHarrisUnitaryCoefficientLie D C ρ

/-- The real coefficient action in the chosen coordinates of the coefficient space. -/
def cmHarrisFullCoefficientFrameAction (t : Gℝ) : Vc →L[ℂ] Vc :=
  ((e).toLinearMap.comp ((cmHarrisRealCoefficientRep D C ρ t).comp
    (e).symm.toLinearMap)).toContinuousLinearMap

/-- Evaluation of an induced slice tensor, with the frame action, is twisted evaluation. -/
theorem cmHarrisFullSliceTensor_twistedEval (t : Gℝ) (g : Gf) (h : G¹) (u : S ⊗[ℂ] Wℂ) :
    cmHarrisFullCoefficientFrameAction D C ρ t
      (e ((harrisUnitaryTensorToInduced hξ ((cmHarrisFullSliceTensor D C U ρ t g).1 u)).val h)) =
        cmHarrisFullTwistedTensorEval D U C ρ (t * j h) g u := by
  let eval := (LinearMap.proj h).comp (harrisUnitarySmoothInduced Δ ρc).subtype
  let φ := (cmHarrisFullCoefficientFrameAction D C ρ t).toLinearMap.comp
    ((e).toLinearMap.comp
      (eval.comp ((harrisUnitaryTensorToInduced hξ).comp (cmHarrisFullSliceTensor D C U ρ t g).1)))
  have he : φ = cmHarrisFullTwistedTensorEval D U C ρ (t * j h) g := by
    refine TensorProduct.ext' fun f w => ?_
    change (cmHarrisFullCoefficientFrameAction D C ρ t)
      (e ((harrisUnitaryTensorToInduced hξ
        (TensorProduct.map (cmHarrisFullSliceRestriction D C U t g) LinearMap.id
          (f ⊗ₜ[ℂ] w))).val h)) = _
    simp only [TensorProduct.map_tmul, LinearMap.id_apply, harrisUnitaryTensorToInduced_tmul,
      cmHarrisFullSliceRestriction_apply]
    let b := f.1.1 (cmHarrisRealPoint D C (t * j h), g)
    change cmHarrisFullCoefficientFrameAction D C ρ t (e (b • (ρc h) w)) = _
    simp only [cmHarrisFullTwistedTensorEval, LinearMap.comp_apply,
      cmHarrisFullTensorEval_tmul, _root_.map_mul, Module.End.mul_apply]
    change e ((cmHarrisRealCoefficientRep D C ρ t)
      ((e).symm (e (b • (ρc h) w)))) =
        e ((cmHarrisRealCoefficientRep D C ρ t) ((ρc h) (b • w)))
    simp only [LinearEquiv.symm_apply_apply, map_smul]
  exact LinearMap.congr_fun he u

/-- The form of a relative cochain in a chosen real frame and finite adelic slice. -/
def cmHarrisFullCochainFormOnSlice {q : ℕ} (c : cmHarrisFullRelativeCochains D C U ρ q)
    (t : Gℝ) (g : Gf) (x : V) : V [⋀^Fin q]→L[ℝ] Vc :=
  ((cmHarrisFullCoefficientFrameAction D C ρ t).restrictScalars ℝ).compContinuousAlternatingMap
    (harrisCochainForm e hξ (cmHarrisFullSliceAlternating D C U ρ t g q c.1) x)

theorem contDiffOn_cmHarrisFullCochainFormOnSlice {q : ℕ}
    (c : cmHarrisFullRelativeCochains D C U ρ q) (t : Gℝ) (g : Gf) :
    ContDiffOn ℝ ∞ (cmHarrisFullCochainFormOnSlice D C U ρ c t g) Ball := by
  exact ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ V Vc Vc (Fin q))
    ((cmHarrisFullCoefficientFrameAction D C ρ t).restrictScalars ℝ)).contDiff.comp_contDiffOn
    (contDiffOn_harrisCochainForm e hξ (cmHarrisFullSliceAlternating D C U ρ t g q c.1))

/-- The slice form, evaluated in the real tangent frame, is twisted cochain evaluation. -/
theorem cmHarrisFullCochainFormOnSlice_frame {q : ℕ}
    (c : cmHarrisFullRelativeCochains D C U ρ q) (t : Gℝ) (g : Gf) (h : G¹)
    (Y : Fin q → HarrisUnitaryLieModel (r + 1) I d) :
    cmHarrisFullCochainFormOnSlice D C U ρ c t g (h • o).val
      (fun i => harrisBallFrame h (Y i : M)) =
        cmHarrisFullTwistedTensorEval D U C ρ (t * j h) g (c.1 fun i => (ι).lieHom (î (Y i))) := by
  let a := cmHarrisFullSliceAlternating D C U ρ t g q c.1
  have ha : a ∈ (Q).cochains ρQ πQ q := cmHarrisFullSliceAlternating_mem D C U ρ t g c
  have hframe := harrisCochainForm_frame («e» := e) («hξ» := hξ) (c := a)
    ha.1.1 (fun k hk x => ha.2 ⟨k, hk⟩ x) h Y
  change (cmHarrisFullCoefficientFrameAction D C ρ t)
    (harrisCochainForm e hξ a (h • o).val (fun i => harrisBallFrame h (Y i : M))) = _
  exact (congrArg (cmHarrisFullCoefficientFrameAction D C ρ t) hframe).trans
    (cmHarrisFullSliceTensor_twistedEval D C U ρ t g h (c.1 fun i => (ι).lieHom (î (Y i))))

/-- Exterior differentiation on each slice agrees with the relative differential. -/
theorem cmHarrisFullCochainFormOnSlice_differential {q : ℕ}
    (c : cmHarrisFullRelativeCochains D C U ρ q)
    (c' : cmHarrisFullRelativeCochains D C U ρ (q + 1))
    (hd : chevalleyEilenbergDifferential πT q c.1 = ⇑c'.1)
    (t : Gℝ) (g : Gf) {z : V} (hz : z ∈ Ball) :
    extDeriv (cmHarrisFullCochainFormOnSlice D C U ρ c t g) z =
      cmHarrisFullCochainFormOnSlice D C U ρ c' t g z := by
  have hdiff := (contDiffOn_harrisCochainForm e hξ
    (cmHarrisFullSliceAlternating D C U ρ t g q c.1)).contDiffAt
      (isOpen_harrisNegativeBallSet r |>.mem_nhds hz)
  unfold cmHarrisFullCochainFormOnSlice
  rw [extDeriv_compContinuousAlternatingMap _ (hdiff.differentiableAt (by simp))]
  exact congrArg _ (extDeriv_harrisCochainForm Δ ρc e hξ
    (cmHarrisFullSliceAlternating_mem D C U ρ t g c)
    (cmHarrisFullSliceAlternating_mem D C U ρ t g c')
    (cmHarrisFullSliceAlternating_differential D C U ρ t g c c' hd) hz)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
