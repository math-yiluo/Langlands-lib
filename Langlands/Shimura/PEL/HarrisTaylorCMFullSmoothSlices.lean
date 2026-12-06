import Langlands.Shimura.PEL.HarrisTaylorCMSliceRestriction
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientUnitaryDifferential
import Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions
import Langlands.Shimura.LevelHeckeRelativeCohomology

/-! # Slices of fixed-level smooth Harris CM functions -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal Langlands.Archimedean.HarishChandraPair
  Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "Kc" => harrisUnitaryCompact n I d
local notation "ιQ" => D.actualUnitaryPairInclusion C

local instance cmHarrisFullSliceFintypeEmb : Fintype I := Fintype.ofFinite I

variable (U : SmallCMLevel D)

local notation "Kf" => (inverseOpposite U.obj).subgroup

/-- The smooth rationally invariant functions fixed by the ordinary level of `U`. -/
abbrev cmHarrisFullLevelFunctions := fixedVectors D.rationalFiniteAction Kf

local notation "S" => cmHarrisFullLevelFunctions D U
local notation "σK" => fixedLevelGroupAction Kf (D.rationalKAction C)
  (D.rationalFiniteAction_rationalKAction C)
local notation "σL" => fixedLevelLieAction Kf (D.rationalLie C)
  (D.rationalFiniteAction_rationalLie C)
local notation "Δ" => (⊥ : Subgroup G¹)
local notation "Q" => harrisUnitarySmoothQuotient n I d Δ

omit [IsCMField F] in
/-- A fixed-level function is invariant under right translation by its level. -/
theorem cmHarrisFullLevelFunction_mul_level (f : S) (x : D.AdelicPoints) (k : Kf) :
    f.1.1 (x.1, x.2 * k.val) = f.1.1 x := by
  have h := congrArg (fun φ : D.rationalSmoothFunctions => φ.val x) (f.2 k)
  change (D.finiteTranslation k.1 (D.rationalToSmooth f.1)).val x = _ at h
  rw [D.finiteTranslation_apply_coe] at h
  exact h

omit [IsCMField F] in
/-- A fixed-level function is invariant under left translation by rational points. -/
theorem cmHarrisFullLevelFunction_rational (f : S)
    (γ : (σ).similitudes) (x : D.AdelicPoints) :
    f.1.1 (D.rationalDiagonal γ * x) = f.1.1 x :=
  D.rationalToSmooth_mem f.1 γ x

/-- A smooth rationally invariant function fixed by the level. -/
def cmHarrisFullLevelFunctionMk (f : D.AdelicPoints → ℂ)
    (hs : f ∈ D.smoothFunctions) (hΓ : ∀ γ x, f (D.rationalDiagonal γ * x) = f x)
    (hU : ∀ (k : Kf) (x : D.AdelicPoints), f (x.1, x.2 * k.val) = f x) : S := by
  refine ⟨⟨f, (D.mem_rationalSmoothFunctions_iff f).mpr ⟨hs, hΓ⟩⟩, ?_⟩
  intro k
  apply Subtype.ext
  funext x
  change (D.finiteTranslation k.1 (⟨f, hs⟩ : D.smoothFunctions)).val x = f x
  exact (D.finiteTranslation_apply_coe k.1 _ x).trans (hU k x)

private def cmHarrisFullSliceFunction (t : Gℝ) (g : Gf) (f : S) (u : G¹) : ℂ :=
  f.1.1 (cmHarrisRealPoint D C (t * j u), g)

omit [IsCMField F] in
/-- The slice function is smooth in the exponential chart at every point. -/
theorem contDiffAt_cmHarrisFullSliceFunction (t : Gℝ) (g : Gf) (f : S) (x : G¹) :
    ContDiffAt ℝ ∞ (fun Y : HarrisUnitaryLieModel n I d =>
      cmHarrisFullSliceFunction D C U t g f (harrisUnitaryExp n I d Y * x)) 0 := by
  let point (Y : HarrisUnitaryLieModel n I d) :=
    cmHarrisRealPoint D C (t * j (harrisUnitaryExp n I d Y * x))
  let coord (Y : HarrisUnitaryLieModel n I d) := D.realCoordinates (point Y).realElement
  let e := (D.realMatrixEquiv C).symm.toLinearEquiv.trans D.realCoordinates
  have hcoord : ContDiff ℝ ∞ coord := by
    change ContDiff ℝ ∞ (fun Y : HarrisUnitaryLieModel n I d =>
      e (t.1.1.val * (NormedSpace.exp (Y : M) * x.1.val)))
    apply e.toLinearMap.toContinuousLinearMap.contDiff.comp
    exact contDiff_const.mul
      (((Langlands.LinearLieGroup.contDiff_exp M).comp
        (HarrisUnitaryLieModel n I d).subtypeL.contDiff).mul contDiff_const)
  obtain ⟨Ω, F₀, hΩ, h₀, hF₀, hf⟩ :=
    D.smoothFunctions_isSmoothIn (D.rationalToSmooth f.1) g (point 0)
  change coord 0 ∈ Ω at h₀
  have hOpen := hΩ.mem_nhds h₀
  refine ((hF₀.contDiffAt hOpen).comp 0 hcoord.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hcoord.continuous.continuousAt.preimage_mem_nhds hOpen] with Y hY
  exact hf (point Y) hY

/-- Restrict a fixed-level smooth function to the norm-one group in frame `t` at `g`. -/
def cmHarrisFullSliceRestriction (t : Gℝ) (g : Gf) : S →ₗ[ℂ] Q where
  toFun f := ⟨descend Δ (cmHarrisFullSliceFunction D C U t g f) (fun δ x => by
    have hδ : (δ : G¹) = 1 := δ.2
    rw [hδ, one_mul]), fun x => contDiffAt_cmHarrisFullSliceFunction D C U t g f x⟩
  map_add' f f' := by
    apply Subtype.ext
    funext x
    exact Quotient.inductionOn' x fun _ => rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    exact Quotient.inductionOn' x fun _ => rfl

omit [IsCMField F] in
theorem cmHarrisFullSliceRestriction_apply (t : Gℝ) (g : Gf) (f : S) (x : G¹) :
    (cmHarrisFullSliceRestriction D C U t g f).val (leftQuotientMap Δ x) =
      f.1.1 (cmHarrisRealPoint D C (t * j x), g) :=
  rfl

/-- The slice restriction intertwines the compact action with right translation. -/
theorem cmHarrisFullSliceRestriction_compact (t : Gℝ) (g : Gf) (k : Kc) (f : S) :
    cmHarrisFullSliceRestriction D C U t g (σK ((ιQ).groupHom k) f) =
      harrisUnitarySmoothCompactAction n I d Δ k (cmHarrisFullSliceRestriction D C U t g f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun x => ?_
  change (D.realTranslation ((ιQ).groupHom k).1 (D.rationalToSmooth f.1)).val
    (cmHarrisRealPoint D C (t * j x), g) =
    f.1.1 (cmHarrisRealPoint D C (t * j (x * k.1)), g)
  have hk : ((ιQ).groupHom k).1 = cmHarrisRealPoint D C (j k.1) := by
    rfl
  rw [D.realTranslation_apply_coe, hk, ← cmHarrisRealPoint_mul, mul_assoc, ← (j).map_mul]
  rfl

private theorem cmHarrisFullSliceRestriction_lie_real (t : Gℝ) (g : Gf)
    (Y : HarrisUnitaryLieModel n I d) (f : S) :
    cmHarrisFullSliceRestriction D C U t g (σL ((ιQ).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M))) f) =
      harrisUnitarySmoothDifferential Δ (HarrisUnitaryLieAlgebra.mk (Y : M))
        (cmHarrisFullSliceRestriction D C U t g f) := by
  have hval (a : S) (u : G¹) :
      (cmHarrisFullSliceRestriction D C U t g a).val (leftQuotientMap Δ u) =
        a.1.1 (cmHarrisRealPoint D C (t * j u), g) := rfl
  have hLie (X : D.realLieAlgebra) (x : D.rationalInvolution.Points ℝ) :
      (σL ((1 : ℂ) ⊗ₜ[ℝ] X) f).1.1 (x, g) =
        D.rightDerivative C X (fun y => f.1.1 (y, g)) x := by
    change (D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] X) (D.rationalToSmooth f.1)).val (x, g) = _
    rw [D.smoothLie_tmul C, one_smul]
    rfl
  have hinc : (ιQ).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M)) =
      (D.complexLieChartEquiv C).symm
        (harrisUnitaryLieInclusion n I (HarrisUnitaryLieAlgebra.mk (Y : M))) := rfl
  obtain ⟨X, hX, hExp⟩ := cmHarris_pointsExp_normOne D C Y
  rw [harrisUnitarySmoothDifferential_real]
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun u => ?_
  change (cmHarrisFullSliceRestriction D C U t g
      (σL ((ιQ).lieHom (HarrisUnitaryLieAlgebra.mk (Y : M))) f)).val (leftQuotientMap _ u) = _
  rw [hval, hinc, hX, hLie,
    harrisUnitaryRealRightAction_apply]
  unfold CentralSimpleUnitaryData.rightDerivative harrisUnitaryRealRightDerivative
  congr 1
  funext s
  change f.1.1 (cmHarrisRealPoint D C (t * j u) * D.pointsExp C (s • X), g) =
    (cmHarrisFullSliceRestriction D C U t g f).val
      (leftQuotientMap Δ (u * harrisUnitaryExp n I d (s • Y)))
  rw [hval, _root_.map_mul, ← mul_assoc, ← hExp, cmHarrisRealPoint_mul D C (t * j u),
    cmHarrisRealPoint_chart]

/-- The slice restriction intertwines the complexified norm-one Lie action. -/
theorem cmHarrisFullSliceRestriction_lie (t : Gℝ) (g : Gf)
    (X : HarrisUnitaryLieAlgebra n I) (f : S) :
    cmHarrisFullSliceRestriction D C U t g (σL ((ιQ).lieHom X) f) =
      harrisUnitarySmoothLieAction Δ X (cmHarrisFullSliceRestriction D C U t g f) := by
  rw [← harrisUnitarySmoothDifferential_eq_lieAction]
  obtain ⟨Y, Z, rfl⟩ : ∃ Y Z : HarrisUnitaryLieModel n I d, X = HarrisUnitaryLieAlgebra.mk (Y : M) +
      (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
    exists_harrisUnitaryRealDirections X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cmHarrisFullSliceRestriction_lie_real D C U t g]

local instance cmHarrisFullLevelEndLieRing : LieRing (Module.End ℂ S) :=
  @LieRing.ofAssociativeRing _ (Module.End.instRing (R := ℂ) (N₁ := S))

/-- The slice restriction is an intertwiner for the norm-one stabilizer pair. -/
def cmHarrisFullSliceIntertwiner (t : Gℝ) (g : Gf) :
    coefficientIntertwiners (V := S) ((σK).comp (ιQ).groupHom) ((σL).comp (ιQ).lieHom)
      (harrisUnitarySmoothCompactAction n I d Δ) (harrisUnitarySmoothLieAction Δ) :=
  ⟨cmHarrisFullSliceRestriction D C U t g, mem_coefficientIntertwiners.mpr
    ⟨cmHarrisFullSliceRestriction_compact D C U t g, cmHarrisFullSliceRestriction_lie D C U t g⟩⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
