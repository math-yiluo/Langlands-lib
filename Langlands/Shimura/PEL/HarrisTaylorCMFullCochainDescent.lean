import Langlands.Shimura.PEL.HarrisTaylorCMFullCochainSlices
import Langlands.Shimura.PEL.HarrisTaylorCMFullDeRhamCover

/-! # Descent of fixed-level Harris CM cochains -/

noncomputable section

open NumberField _root_.Algebra TopologicalSpace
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
open Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormComplex SmoothFormExactness
  LocalSectionDescent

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
  [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G⁺" => harrisPositiveSubgroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => D.rationalInvolution.similitudes
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion
local notation "z∞" => harrisSplitCentralScalar (r + 1) I d
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "K∞" => D.archimedeanCentralizer C
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "S" => cmHarrisFullLevelFunctions D U
local notation "Wℂ" => ℂ ⊗[K] W
local notation "ρT" => cmHarrisFullTensorCompactAction D C U ρ
local notation "πT" => cmHarrisFullTensorLieAction D C U ρ
local notation "e" => cmHarrisCoefficientCoordinates K W
local notation "ρℝ" => cmHarrisRealCoefficientRep D C ρ
local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "Eval" => cmHarrisFullTwistedTensorEval D U C ρ
local notation "Cq" => cmHarrisFullRelativeCochains D C U ρ
local notation "α" => cmHarrisFullCochainFormOnSlice D C U ρ
local notation "Ball" => harrisNegativeBallSet r
local notation "V" => (Fin r → ℂ)
local notation "Vc" => (CoefficientIndex K W → ℂ)
local notation "Alt" q => (V [⋀^Fin q]→L[ℝ] Vc)
local notation "M" => (I → Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
local notation "o" => harrisBallOrigin r
local notation "î" => harrisUnitaryLieModelInclusion (r + 1) I d
local notation "ι" => D.actualUnitaryPairInclusion C

local instance cmHarrisFullDescentFintypeEmb : Fintype I := Fintype.ofFinite I

private local instance : AddCommGroup S := Submodule.addCommGroup _

private local instance : AddCommGroup (S ⊗[ℂ] Wℂ) :=
  TensorProduct.addCommGroup (R := ℂ) («M» := S) (N := Wℂ)

local instance : LieRing (Module.End ℂ (S ⊗[ℂ] Wℂ)) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := S ⊗[ℂ] Wℂ))

/-- Twisted evaluation after the diagonal stabilizer action is evaluation at the translated
real point. -/
theorem cmHarrisFullTwistedTensorEval_stabilizer (t : Gℝ) (g : Gf) (k : K∞) (u : S ⊗[ℂ] Wℂ) :
    Eval t g (ρT k u) = Eval (t * chart k.val) g u := by
  have he : (Eval t g).comp (ρT k) = Eval (t * chart k.val) g := by
    refine TensorProduct.ext' fun f w => ?_
    simp only [LinearMap.comp_apply, cmHarrisFullTensorCompactAction, Representation.tprod_apply,
      TensorProduct.map_tmul, cmHarrisFullTwistedTensorEval, cmHarrisFullTensorEval_tmul,
      LinearEquiv.coe_coe,
      _root_.map_mul, Module.End.mul_apply, map_smul]
    have hf : (fixedLevelGroupAction Kf (D.rationalKAction C)
        (D.rationalFiniteAction_rationalKAction C) k f).1.1 (cmHarrisRealPoint D C t, g) =
        f.1.1 (cmHarrisRealPoint D C (t * chart k.val), g) := by
      change (D.realTranslation k.val (D.rationalToSmooth f.1)).val
        (cmHarrisRealPoint D C t, g) = _
      rw [D.realTranslation_apply_coe, cmHarrisRealPoint_mul, cmHarrisRealPoint_chart]
      rfl
    have hk : D.coefficientKRepresentation C ρ k = ρℝ (chart k.val) := by
      rw [← coefficientRepresentation_cmHarrisRealPoint, cmHarrisRealPoint_chart]
      rfl
    rw [hf, hk]
  exact LinearMap.congr_fun he u

theorem cmHarrisFullTwistedTensorEval_scalar (t : Gℝ) (g : Gf) (a : Units.posSubgroup ℝ)
    {q : ℕ} (c : Cq q) (Y : Fin q → D.complexLieAlgebra) :
    Eval (t * z∞ a.val) g (c.1 Y) = Eval t g (c.1 Y) := by
  let k := D.positiveRealScalarStabilizer C a
  have hk : chart k.val = z∞ a.val := by
    apply (chart).symm.injective
    change (chart).symm (chart k.val) = cmHarrisRealPoint D C (z∞ a.val)
    rw [MulEquiv.symm_apply_apply, cmHarrisRealPoint_splitScalar]
    rfl
  have hc := c.2.2 k Y
  simp only [k, D.positiveRealScalarStabilizer_ad C] at hc
  calc
    _ = Eval (t * chart k.val) g (c.1 Y) := by rw [hk]
    _ = Eval t g (ρT k (c.1 Y)) := (cmHarrisFullTwistedTensorEval_stabilizer D C U ρ t g k _).symm
    _ = _ := congrArg (Eval t g) hc.symm

local notation "T" => CMHarrisBallTransverse D C
local notation "BΓ" => CMHarrisFullCoverGroup D C U
local notation "p" => cmHarrisFullCoverProjection D C U
local notation "act" => cmHarrisFullCoverAction D C U
local notation "coeff" => cmHarrisFullCoverCoefficient D C U ρF
local notation "O" => (Opens.map p).obj ⊤

theorem cmHarrisFullCochainFormOnSlice_mul_level {q : ℕ} (c : Cq q) (t : Gℝ)
    (g : Gf) (k : Kf) {z : V} (hz : z ∈ Ball) :
    α c t (g * k.val) z = α c t g z := by
  ext v
  obtain ⟨h, Y, rfl, rfl⟩ := @exists_harrisBallFrame_eq r I _ _ d q z hz v
  rw [cmHarrisFullCochainFormOnSlice_frame, cmHarrisFullCochainFormOnSlice_frame,
    cmHarrisFullTwistedTensorEval_mul_level]

/-- The change-of-frame formula under all labels on the translated cover. -/
theorem cmHarrisFullCochainFormOnSlice_transform {q : ℕ} (c : Cq q) (b : BΓ)
    (x y : Space Ball T) (hxy : labelRel (actInv act) (actRT BΓ T) b x y) :
    α c y.2.1.ofTopology y.2.2 y.1.val =
      transform (actInv act) (actCoeff coeff) q b y (α c x.2.1.ofTopology x.2.2 x.1.val) := by
  let h₀ := harrisPositiveUnitaryProjection b.2
  obtain ⟨hy, ht, hg⟩ := (cmHarrisFullCover_actRel_iff D C U b x y).mp hxy
  refine ContinuousAlternatingMap.ext fun v => ?_
  obtain ⟨h, Y, hh, rfl⟩ := @exists_harrisBallFrame_eq r I _ _ d q y.1.val y.1.2 v
  let h₁ := h₀⁻¹ * h
  have hmul : h₀ * h₁ = h := mul_inv_cancel_left _ _
  have hpoint : (h₁ • o).val = x.1.val := by
    apply congrArg Subtype.val
    have hy' : h • o = y.1 := Subtype.ext hh
    change (h₀⁻¹ * h) • o = x.1
    rw [mul_smul, hy', hy]
    exact inv_smul_smul h₀ x.1
  have hinv : actInv act b = harrisBallMap h₀⁻¹ := by
    change harrisBallMap (harrisPositiveUnitaryProjection b.2⁻¹) = _
    rw [map_inv]
  have hframe (i : Fin q) : fderiv ℝ (actInv act b) y.1.val (harrisBallFrame h (Y i : M)) =
      harrisBallFrame h₁ (Y i : M) := by
    rw [hinv, ← hh, ← harrisBallFrame_mul]
  rw [transform_apply]
  simp only [hframe]
  rw [← hpoint, ← hh, cmHarrisFullCochainFormOnSlice_frame, cmHarrisFullCochainFormOnSlice_frame]
  obtain ⟨a, ha⟩ := harrisPositiveUnitaryProjection_factor b.2
  change (b.2 : Gℝ) = z∞ a.val * j h₀ at ha
  have hmul' : (b.2 : Gℝ) * (j h₁ * z∞ (a⁻¹).val) = j h := by
    rw [ha, Subgroup.coe_inv, (z∞).map_inv, ← mul_assoc, mul_assoc (z∞ a.val),
      (harrisSplitCentralScalar_commute (r + 1) I d a.val (j h₀ * j h₁)).eq,
      mul_assoc, mul_inv_cancel, mul_one, ← (j).map_mul, hmul]
  have hre : y.2.1.ofTopology * j h = C.rationalMap b.1.1 * (x.2.1.ofTopology * j h₁ * z∞ (a⁻¹).val) := by
    rw [ht, ← hmul']
    group
  let u := c.1 (fun i => (ι).lieHom (î (Y i)))
  change Eval (y.2.1.ofTopology * j h) y.2.2 u =
    ρF b.1.1 (Eval (x.2.1.ofTopology * j h₁) x.2.2 u)
  rw [hre, hg, ← Subgroup.coe_inv, cmHarrisFullTwistedTensorEval_mul_level,
    cmHarrisFullTwistedTensorEval_rational, cmHarrisFullTwistedTensorEval_scalar D C U ρ _ _ _ c]

/-- The global form on the translated ball cover given by all slices of a cochain. -/
def cmHarrisFullCochainGlobalForm {q : ℕ} (c : Cq q) : O → Alt q :=
  fun x => α c x.1.2.1.ofTopology x.1.2.2 x.1.1.val

local notation "β" => cmHarrisFullCochainGlobalForm D C U ρ

theorem cmHarrisFullCochainGlobalForm_mem {q : ℕ} (c : Cq q) :
    β c ∈ sections p (forms (F := Vc) Ball T (isOpen_harrisNegativeBallSet r) q)
      (labelRel (actInv act) (actRT BΓ T)) (fun b _ y => transform (actInv act) (actCoeff coeff) q b y)
      ⊤ := by
  refine ⟨fun x => ?_, fun b x y hxy => cmHarrisFullCochainFormOnSlice_transform D C U ρ c b x.1 y.1 hxy⟩
  let N := {s : T | s.1 = x.1.2.1 ∧ x.1.2.2⁻¹ * s.2 ∈ Kf}
  refine ⟨Ball, N, α c x.1.2.1.ofTopology x.1.2.2,
    ⟨isOpen_harrisNegativeBallSet r, ?_, fun _ hz => ⟨hz, fun _ _ => trivial⟩⟩, x.1.1.2, ?_,
    contDiffOn_cmHarrisFullCochainFormOnSlice D C U ρ c _ _, fun s hs z hz => ?_⟩
  · apply IsOpen.inter
    · exact (isOpen_discrete {x.1.2.1}).preimage continuous_fst
    · exact (inverseOpposite U.obj).openSubgroup.isOpen.preimage
        (continuous_const.mul continuous_snd)
  · exact ⟨rfl, by simpa only [inv_mul_cancel] using (one_mem Kf : (1 : Gf) ∈ Kf)⟩
  · rw [slice_of_mem _ _ hz (show _ ∈ O from trivial)]
    change α c s.1.ofTopology s.2 z = α c x.1.2.1.ofTopology x.1.2.2 z
    have hs' : s.2 = x.1.2.2 * (⟨x.1.2.2⁻¹ * s.2, hs.2⟩ : Kf).val :=
      (mul_inv_cancel_left _ _).symm
    rw [hs.1, hs', cmHarrisFullCochainFormOnSlice_mul_level D C U ρ c _ _ _ hz]

open Langlands.Cohomology.CompactScalarExtensionMap

local notation "Ω" => sectionsComplex (cmHarrisFullFormComplex D C U ρF)

/-- The global sections of the translated-ball forms associated with relative cochains. -/
def cmHarrisFullCochainSection (q : ℕ) : Cq q →ₗ[ℂ] (Ω).X q where
  toFun c := ⟨β c, cmHarrisFullCochainGlobalForm_mem D C U ρ c⟩
  map_add' c c' := Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun v => by
    obtain ⟨h, Y, hh, rfl⟩ := @exists_harrisBallFrame_eq r I _ _ d q x.1.1.val x.1.1.2 v
    change α (c + c') x.1.2.1.ofTopology x.1.2.2 x.1.1.val _ =
      (α c x.1.2.1.ofTopology x.1.2.2 x.1.1.val +
        α c' x.1.2.1.ofTopology x.1.2.2 x.1.1.val) _
    simp only [ContinuousAlternatingMap.add_apply, ← hh, cmHarrisFullCochainFormOnSlice_frame,
      Submodule.coe_add, add_apply, map_add]
  map_smul' a c := Subtype.ext <| funext fun x => ContinuousAlternatingMap.ext fun v => by
    obtain ⟨h, Y, hh, rfl⟩ := @exists_harrisBallFrame_eq r I _ _ d q x.1.1.val x.1.1.2 v
    change α (a • c) x.1.2.1.ofTopology x.1.2.2 x.1.1.val _ =
      (a • α c x.1.2.1.ofTopology x.1.2.2 x.1.1.val) _
    simp only [ContinuousAlternatingMap.smul_apply, ← hh,
      cmHarrisFullCochainFormOnSlice_frame, Submodule.coe_smul, smul_apply, map_smul]

theorem cmHarrisFullCochainSection_d {q : ℕ} (c : Cq q) (c' : Cq (q + 1))
    (hd : chevalleyEilenbergDifferential πT q c.1 = ⇑c'.1) :
    ((Ω).d q (q + 1)).hom (cmHarrisFullCochainSection D C U ρ q c) =
      cmHarrisFullCochainSection D C U ρ (q + 1) c' := by
  rw [CategoryTheory.Functor.mapHomologicalComplex_obj_d, formComplex_d]
  refine Subtype.ext (funext fun x => ?_)
  change formDeriv O (β c) x = β c' x
  rw [formDeriv]
  have hes : slice O (β c) x.1.2 =ᶠ[nhds x.1.1.val] α c x.1.2.1.ofTopology x.1.2.2 := by
    filter_upwards [(isOpen_harrisNegativeBallSet r).mem_nhds x.1.1.2] with z hz
    exact slice_of_mem _ _ hz (show _ ∈ O from trivial)
  rw [hes.extDeriv_eq]
  exact cmHarrisFullCochainFormOnSlice_differential D C U ρ c c' hd _ _ x.1.1.2

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
