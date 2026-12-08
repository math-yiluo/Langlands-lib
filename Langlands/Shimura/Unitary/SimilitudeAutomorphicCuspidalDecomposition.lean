import Langlands.Shimura.Unitary.SimilitudeAutomorphicCuspidalL2
import Langlands.Shimura.Unitary.SimilitudeAutomorphicRealization
import Langlands.Automorphic.GroupSchemeCanonicalClassicalCuspidalClassBijectionProof
import Langlands.Automorphic.GroupSchemeFiniteVectorDifferential
import Langlands.Global.CanonicalL2LieDerivativeProof

/-! # Decomposition of the forms of trivial positive real character

See `SimilitudeAutomorphicCuspidalDecomposition.md`.
-/

noncomputable section

open scoped Classical TensorProduct CategoryTheory.MonObj Topology Manifold ContDiff
open NumberField CategoryTheory AlgebraicGeometry MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions Langlands.FiniteVectors InfiniteAdelicGroupPoints
open Langlands.Geometry.Manifold

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

section Decomposition

variable (hD : D.IsDivision) (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
  {N : ℕ} (rho : MatrixRepresentation D.rationalGroupScheme (Fin N))
  (hPD : ParabolicDynamicStatement.{0}) (hG : IsConnectedReductive D.rationalGroupScheme)
  (hrho : IsClosedSubgroup rho) (hN : 0 < N)
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  (hK₀ : AdelicGroupPoints.IsMaximalCompactSubgroup ℚ D.rationalGroupScheme K₀)
  (hK₀inf : K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom =
    D.infiniteRealMaximalCompact C)

set_option quotPrecheck false

local notation "GG" => D.rationalGroupScheme
local notation "μ₀" => canonicalMeasure ℚ D.rationalGroupScheme
local notation "Forms₁" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) 1
local notation "Kinf" =>
  K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom
local notation "hcalc₀" => adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth
local notation "Φ₁" => D.cuspidalL2Map C hD hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) rho hPD hG hrho hN
  hK₀.isMaximalCompact_comap_ofInfinite hK₀inf.le
local notation "C₁" => (canonicalCuspidalFormL2Image ℚ D.rationalGroupScheme
  centralSplitTorusCharacter
  (K₀.comap (AdelicGroupPoints.ofInfinite ℚ D.rationalGroupScheme).toMonoidHom) rho hsmooth
  (adelicDifferentialCommutator_of_smooth ℚ D.rationalGroupScheme hsmooth) hPD hG hrho
  hK₀.isMaximalCompact_comap_ofInfinite hN).toSubmodule
local notation "R₀" => canonicalL2BoundedRightAction (F := ℚ) (G := D.rationalGroupScheme) hG

include hK₀inf in
/-- The archimedean factor of `K₀` contains the compact part `K_c` of `K_∞`. -/
theorem infiniteArchimedeanCompact_le_comap_ofInfinite :
    D.infiniteArchimedeanCompact C ≤ Kinf := by
  rw [hK₀inf]
  exact D.infiniteArchimedeanCompact_le_infiniteRealMaximalCompact C

/-- **The range of `Φ`** is the square-integrable classical cuspidal image. -/
theorem range_cuspidalL2Map : LinearMap.range Φ₁ = C₁ := by
  ext v
  exact D.mem_range_cuspidalL2Map_iff C hD hsmooth hcalc₀ rho hPD hG hrho hN
    hK₀.isMaximalCompact_comap_ofInfinite
    (D.infiniteArchimedeanCompact_le_comap_ofInfinite C hK₀inf) hK₀inf.le v

omit [IsScalarTower E K A] in
/-- The classical cuspidal image consists of cuspidal `K₀`-finite smooth vectors and is stable
under `K_∞ = K₀ ∩ GG(ℝ)`, `GG(𝔸_f)` and the Lie derivatives. -/
theorem canonicalCuspidalImage_properties :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := smoothChartedSpace ℚ GG hsmooth
    C₁ ≤ canonicalFullAEL2CuspidalSubmodule ℚ GG centralSplitTorusCharacter hPD hG ⊓
        canonicalL2FiniteSubmodule hG K₀ ⊓
        Langlands.Archimedean.smoothVectors 𝓘(ℝ, smoothModel ℚ d)
          ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) ∧
      (∀ k : Kinf, ∀ x ∈ C₁, R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) x ∈ C₁) ∧
      (∀ l : FiniteAdelicGroupPoints ℚ GG, ∀ x ∈ C₁,
        R₀ (AdelicGroupPoints.ofFinite ℚ GG l) x ∈ C₁) ∧
      ∀ X : smoothModel ℚ d, ∀ x ∈ C₁,
        Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d)
          ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) X x ∈ C₁ := by
  obtain ⟨-, hle, hstab, -⟩ :=
    groupSchemeCanonicalClassicalCuspidalClassBijection ℚ GG hPD hG K₀ hK₀ rho hN hrho hsmooth
  exact ⟨hle, hstab⟩

/-- `Φ φ` is a smooth vector for `GG(ℝ)`. -/
theorem cuspidalL2Map_mem_smoothVectors (φ : Forms₁) :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := smoothChartedSpace ℚ GG hsmooth
    Φ₁ φ ∈ Langlands.Archimedean.smoothVectors 𝓘(ℝ, smoothModel ℚ d)
      ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) := by
  have hφ : Φ₁ φ ∈ C₁ := by
    rw [← D.range_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
    exact ⟨φ, rfl⟩
  exact ((D.canonicalCuspidalImage_properties hsmooth rho hPD hG hrho hN hK₀).1 hφ).2

/-- `Φ φ` is a cuspidal `K₀`-finite vector. -/
theorem cuspidalL2Map_mem_finite (φ : Forms₁) :
    Φ₁ φ ∈ canonicalFullAEL2CuspidalSubmodule ℚ GG centralSplitTorusCharacter hPD hG ⊓
      canonicalL2FiniteSubmodule hG K₀ := by
  have hφ : Φ₁ φ ∈ C₁ := by
    rw [← D.range_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
    exact ⟨φ, rfl⟩
  exact ((D.canonicalCuspidalImage_properties hsmooth rho hPD hG hrho hN hK₀).1 hφ).1

/-! ### The Lie derivatives of `Φ φ` -/

include hD hsmooth rho hK₀inf in
/-- The pulled-back function of a form of trivial positive real character, as a finite
plot-smooth rational function on `GG(𝔸)`. -/
private theorem pullback_spec (φ : Forms₁) :
    IsLeftInvariantUnder ℚ GG (AdelicGroupPoints.rationalSubgroup ℚ GG)
        (φ.1.1 ∘ D.adelicPointsContinuousEquiv) ∧
      IsAdelicSmoothFunction ℚ GG (φ.1.1 ∘ D.adelicPointsContinuousEquiv) := by
  have h := D.isAutomorphicFunctionOn_comp C hD hsmooth hcalc₀ hK₀inf.le rho φ.1.2
    (D.automorphicCharacterForms_one_realScalar C φ)
  exact ⟨h.1, h.2.1⟩

set_option maxHeartbeats 1600000 in
/-- **`Φ` intertwines the Lie actions.** For a tangent vector `X` of `GG(𝔸_{ℚ,∞})` at `1` and
`x ∈ 𝔤_ℂ` corresponding to `1 ⊗ X`, the `L²` Lie derivative of `Φ φ` along `X` is
`Φ (x · φ)`. -/
theorem lieDerivative_cuspidalL2Map :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := smoothChartedSpace ℚ GG hsmooth
    letI := smoothLieGroup ℚ GG hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
      LieGroup.of_le (n := ∞) (by simp)
    ∀ (X : smoothModel ℚ d) (x : D.complexLieAlgebra),
      D.complexAdelicLieEquiv C hsmooth x = (1 : ℂ) ⊗ₜ[ℝ] X → ∀ φ : Forms₁,
      Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d)
          ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) X (Φ₁ φ) =
        Φ₁ (D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
          (D.positiveRealScalarStabilizer_ad C) x φ) := by
  intro X x hx φ
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := smoothChartedSpace ℚ GG hsmooth
  let := smoothLieGroup ℚ GG hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨hΓ, hs⟩ := pullback_spec D C hD hsmooth rho hK₀inf φ
  set f₀ : FinitePlotSmoothRationalFunctions ℚ GG :=
    ofRationalSmoothFunction ℚ GG (φ.1.1 ∘ D.adelicPointsContinuousEquiv) hΓ hs with hf₀
  have hsm := D.cuspidalL2Map_mem_smoothVectors C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ
  have hleft : IsLeftInvariantUnder ℚ GG (canonicalRationalSubgroup ℚ GG)
      (φ.1.1 ∘ D.adelicPointsContinuousEquiv) :=
    D.isLeftInvariantUnder_canonicalRationalSubgroup C hD φ.1.2
      (D.automorphicCharacterForms_one_realScalar C φ)
  have hrep (ψ : Forms₁) : (Φ₁ ψ : CanonicalQuotient ℚ GG → ℂ) =ᵐ[μ₀]
      fun q => ψ.1.1 (D.adelicPointsContinuousEquiv q.out) := by
    refine (D.coeFn_cuspidalL2Map C hD hsmooth hcalc₀ rho hPD hG hrho hN _ hK₀inf.le ψ).trans
      (Filter.Eventually.of_forall fun q => ?_)
    have hq : LeftCosetSpace.mk (canonicalRationalSubgroup ℚ GG) q.out = q := Quotient.out_eq q
    conv_lhs => rw [← hq]
    exact D.cuspidalFormL2Functions_apply C hD hsmooth hcalc₀ rho hPD hG hrho hN _ hK₀inf.le ψ
      q.out
  have hderiv := canonicalL2LieDerivative ℚ GG hG d hsmooth (Φ₁ φ)
    (φ.1.1 ∘ D.adelicPointsContinuousEquiv) hsm hleft hs.2.1 (hrep φ) X
  -- the Harris Lie derivative of `φ` is the differential of the pulled-back function
  have hsmooth₀ : D.automorphicToSmooth C φ.1 = D.finitePlotSmoothToSmooth f₀ := by
    apply Subtype.ext
    funext p
    change φ.1.1 p = φ.1.1 (D.adelicPointsContinuousEquiv (D.adelicPointsContinuousEquiv.symm p))
    rw [ContinuousMulEquiv.apply_symm_apply]
  have hlie : D.automorphicToSmooth C (D.automorphicLie C x φ.1) =
      D.finitePlotSmoothToSmooth (finitePlotSmoothDifferentialAction ℚ GG hsmooth X f₀) := by
    rw [automorphicToSmooth_automorphicLie, hsmooth₀, ← envelopingAction_ι,
      ← finitePlotSmoothToSmooth_envelopingAction, envelopingEquiv_ι, hx,
      actualAdelicEnvelopingAction_generator, actualAdelicComplexDifferential_tmul, one_smul]
  have hval (g : AdelicGroupPoints ℚ GG) :
      (D.automorphicLie C x φ.1).1 (D.adelicPointsContinuousEquiv g) =
        groupDirectionalValue 𝓘(ℝ, smoothModel ℚ d) X
          (functionInfiniteSlice ℚ GG (φ.1.1 ∘ D.adelicPointsContinuousEquiv)
            (AdelicGroupPoints.finite ℚ GG g)) (AdelicGroupPoints.infinite ℚ GG g) := by
    have h1 := congrArg (fun s : D.smoothFunctions =>
      (s : D.AdelicPoints → ℂ) (D.adelicPointsContinuousEquiv g)) hlie
    simp only [finitePlotSmoothToSmooth_coe] at h1
    change (D.automorphicLie C x φ.1).1 (D.adelicPointsContinuousEquiv g) = _ at h1
    rw [h1]
    change D.adelicFunctionEquiv (evaluate ℚ GG
      (finitePlotSmoothDifferentialAction ℚ GG hsmooth X f₀).val)
        (D.adelicPointsContinuousEquiv g) = _
    rw [adelicFunctionEquiv_apply, ContinuousMulEquiv.symm_apply_apply]
    conv_lhs => rw [← AdelicGroupPoints.pair_projections ℚ GG g]
    rw [evaluate_finitePlotSmoothDifferentialAction]
    rfl
  apply Lp.ext
  refine hderiv.trans (Filter.EventuallyEq.symm ((hrep _).trans
    (Filter.Eventually.of_forall fun q => ?_)))
  exact hval q.out

/-! ### `K_∞` on forms of trivial positive real character -/

theorem cuspidalL2Map_injective' : Function.Injective Φ₁ :=
  D.cuspidalL2Map_injective C hD hsmooth hcalc₀ rho hPD hG hrho hN _ hK₀inf.le

/-- The range of `Φ` is stable under right translation by `K_∞ = K₀ ∩ GG(ℝ)`. -/
theorem range_cuspidalL2Map_stable (k : Kinf) :
    ∀ v ∈ LinearMap.range Φ₁, R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) v ∈
      LinearMap.range Φ₁ := by
  rw [D.range_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
  exact (D.canonicalCuspidalImage_properties hsmooth rho hPD hG hrho hN hK₀).2.1 k

/-- Right translation by `k ∈ K_∞` on forms of trivial positive real character, transported
through `Φ`. -/
def cuspidalKOperator (k : Kinf) : Forms₁ →ₗ[ℂ] Forms₁ :=
  (LinearEquiv.ofInjective Φ₁ (D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf)).symm.toLinearMap ∘ₗ
    ((R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val)).toLinearMap.restrict
      (D.range_cuspidalL2Map_stable C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k)) ∘ₗ
    (LinearEquiv.ofInjective Φ₁ (D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf)).toLinearMap

theorem cuspidalL2Map_cuspidalKOperator (k : Kinf) (φ : Forms₁) :
    Φ₁ (D.cuspidalKOperator C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k φ) =
      R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) (Φ₁ φ) := by
  set e := LinearEquiv.ofInjective Φ₁ (D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN
    hK₀ hK₀inf)
  set y := (R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val)).toLinearMap.restrict
    (D.range_cuspidalL2Map_stable C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k) (e φ)
  have h1 : Φ₁ (e.symm y) = (y : Lp ℂ 2 μ₀) := by
    rw [← LinearEquiv.ofInjective_apply (h := D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG
      hrho hN hK₀ hK₀inf), LinearEquiv.apply_symm_apply]
  change Φ₁ (e.symm y) = _
  rw [h1]
  change R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) ((e φ : Lp ℂ 2 μ₀)) = _
  rw [LinearEquiv.ofInjective_apply]

/-- **`K_∞ = K₀ ∩ GG(ℝ)` on forms of trivial positive real character**, transported through `Φ`
from right translation on `L²([GG])`. -/
def cuspidalKAction : Representation ℂ Kinf Forms₁ where
  toFun := D.cuspidalKOperator C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  map_one' := by
    apply LinearMap.ext
    intro φ
    apply D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
    rw [cuspidalL2Map_cuspidalKOperator]
    rw [OneMemClass.coe_one, _root_.map_one, _root_.map_one]
    rfl
  map_mul' k k' := by
    apply LinearMap.ext
    intro φ
    apply D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
    rw [Module.End.mul_apply, cuspidalL2Map_cuspidalKOperator, cuspidalL2Map_cuspidalKOperator,
      cuspidalL2Map_cuspidalKOperator, Subgroup.coe_mul, _root_.map_mul, _root_.map_mul]
    rfl

local notation "κ₁" => D.cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
local notation "πA" => D.automorphicCharacterLieAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_ad C)
local notation "σA" => D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) 1
local notation "ρA" => D.automorphicCharacterKAction C (D.positiveRealScalarStabilizer C) 1
  (D.positiveRealScalarStabilizer_commute C)

theorem cuspidalL2Map_cuspidalKAction (k : Kinf) (φ : Forms₁) :
    Φ₁ (κ₁ k φ) = R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) (Φ₁ φ) :=
  D.cuspidalL2Map_cuspidalKOperator C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf k φ

/-- On `K_c`, the transported action is the action of `K_∞` on forms. -/
theorem cuspidalKAction_eq_automorphicCharacterKAction (k : D.archimedeanCentralizer C)
    (k' : Kinf) (hk : k'.val = D.infiniteAdelicPointsContinuousEquiv.symm k) (φ : Forms₁) :
    κ₁ k' φ = ρA k φ := by
  have := (D.compactCanonicalRationalQuotients C hD).2
  apply D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  rw [cuspidalL2Map_cuspidalKAction, D.cuspidalL2Map_kAction C hD hsmooth hcalc₀ rho hPD hG hrho hN
    _ hK₀inf.le, hk]
  rfl

/-- `Φ` intertwines `GG(𝔸_f)` with right translation on `L²([GG])`. -/
theorem cuspidalL2Map_finiteAction' (l : FiniteAdelicGroupPoints ℚ GG) (φ : Forms₁) :
    R₀ (AdelicGroupPoints.ofFinite ℚ GG l) (Φ₁ φ) =
      Φ₁ (σA (D.finiteAdelicPointsContinuousEquiv l) φ) := by
  rw [D.cuspidalL2Map_finiteAction C hD hsmooth hcalc₀ rho hPD hG hrho hN _ hK₀inf.le,
    ContinuousMulEquiv.symm_apply_apply]
  rfl

omit [IsScalarTower E K A] in
/-- Finite and infinite adelic points commute in `GG(𝔸)`. -/
theorem ofFinite_mul_ofInfinite (l : FiniteAdelicGroupPoints ℚ GG)
    (k : InfiniteAdelicGroupPoints ℚ GG) :
    AdelicGroupPoints.ofFinite ℚ GG l * AdelicGroupPoints.ofInfinite ℚ GG k =
      AdelicGroupPoints.ofInfinite ℚ GG k * AdelicGroupPoints.ofFinite ℚ GG l := by
  apply D.adelicPointsContinuousEquiv.injective
  rw [_root_.map_mul, _root_.map_mul, adelicPointsContinuousEquiv_ofFinite,
    adelicPointsContinuousEquiv_ofInfinite]
  exact Prod.ext (by simp) (by simp)

theorem cuspidalKAction_finiteAction (k : Kinf) (h : D.rationalInvolution.FiniteAdelicPoints)
    (φ : Forms₁) : σA h (κ₁ k φ) = κ₁ k (σA h φ) := by
  apply D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  have hh := D.cuspidalL2Map_finiteAction' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  rw [cuspidalL2Map_cuspidalKAction, ← ContinuousMulEquiv.apply_symm_apply
    D.finiteAdelicPointsContinuousEquiv h, ← hh, ← hh, cuspidalL2Map_cuspidalKAction]
  change (R₀ (AdelicGroupPoints.ofFinite ℚ GG _) * R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val))
    (Φ₁ φ) = (R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) * R₀ (AdelicGroupPoints.ofFinite ℚ GG _))
    (Φ₁ φ)
  rw [← _root_.map_mul, ← _root_.map_mul, D.ofFinite_mul_ofInfinite]

/-! ### The decomposition -/

local notation "S₀" => canonicalFullAEL2CuspidalSubmodule ℚ D.rationalGroupScheme
  centralSplitTorusCharacter hPD hG
local notation "Fn₀" => canonicalL2FiniteSubmodule (F := ℚ) (G := D.rationalGroupScheme) hG K₀

omit [IsScalarTower E K A] in
/-- For an irreducible occurrence `V` in the cuspidal spectrum, the `K₀`-finite vectors `V ∩ Fn`
lie in the classical cuspidal image, are stable under `K_∞`, `GG(𝔸_f)` and the Lie derivatives,
have no stable subspaces other than `0` and themselves, and are dense in `V`. -/
theorem hilbertOccurrence_inf_finite (V : Submodule ℂ (Lp ℂ 2 μ₀))
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG) V)
    (hVS : V ≤ S₀) :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := smoothChartedSpace ℚ GG hsmooth
    (V ⊓ Fn₀ ≤ C₁ ∧
      ((∀ k : Kinf, ∀ x ∈ V ⊓ Fn₀,
          R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) x ∈ V ⊓ Fn₀) ∧
        (∀ l : FiniteAdelicGroupPoints ℚ GG, ∀ x ∈ V ⊓ Fn₀,
          R₀ (AdelicGroupPoints.ofFinite ℚ GG l) x ∈ V ⊓ Fn₀) ∧
        ∀ X : smoothModel ℚ d, ∀ x ∈ V ⊓ Fn₀,
          Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d)
            ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) X x ∈ V ⊓ Fn₀) ∧
      V ⊓ Fn₀ ≠ ⊥ ∧
      ∀ M : Submodule ℂ (Lp ℂ 2 μ₀), M ≤ V ⊓ Fn₀ →
        ((∀ k : Kinf, ∀ x ∈ M, R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) x ∈ M) ∧
          (∀ l : FiniteAdelicGroupPoints ℚ GG, ∀ x ∈ M,
            R₀ (AdelicGroupPoints.ofFinite ℚ GG l) x ∈ M) ∧
          ∀ X : smoothModel ℚ d, ∀ x ∈ M,
            Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d)
              ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) X x ∈ M) →
        M = ⊥ ∨ M = V ⊓ Fn₀) ∧
    (V ⊓ Fn₀).topologicalClosure = V := by
  obtain ⟨-, -, -, hocc, -⟩ :=
    groupSchemeCanonicalClassicalCuspidalClassBijection ℚ GG hPD hG K₀ hK₀ rho hN hrho hsmooth
  exact hocc V ⟨hV, hVS⟩

/-- Since `Φ φ` is always `K₀`-finite, `Φ φ ∈ V` exactly when `Φ φ ∈ V ∩ Fn`. -/
theorem mem_comap_cuspidalL2Map_iff (V : Submodule ℂ (Lp ℂ 2 μ₀)) (φ : Forms₁) :
    φ ∈ V.comap Φ₁ ↔ Φ₁ φ ∈ V ⊓ Fn₀ :=
  ⟨fun h => ⟨h, (D.cuspidalL2Map_mem_finite C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf φ).2⟩,
    fun h => h.1⟩

/-- A subspace of `L²([GG])` stable under the Lie derivatives contains `Φ (x · φ)` for every
`x ∈ 𝔤_ℂ` whenever it contains `Φ φ`. -/
theorem cuspidalL2Map_lie_mem :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := smoothChartedSpace ℚ GG hsmooth
    letI := smoothLieGroup ℚ GG hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
      LieGroup.of_le (n := ∞) (by simp)
    ∀ M : Submodule ℂ (Lp ℂ 2 μ₀),
      (∀ X : smoothModel ℚ d, ∀ v ∈ M, Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d)
          ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) X v ∈ M) →
      ∀ (x : D.complexLieAlgebra) (φ : Forms₁), Φ₁ φ ∈ M → Φ₁ (πA x φ) ∈ M := by
  intro M hM x φ hφ
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := smoothChartedSpace ℚ GG hsmooth
  let := smoothLieGroup ℚ GG hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨y, rfl⟩ := (D.complexAdelicLieEquiv C hsmooth).symm.surjective x
  induction y using TensorProduct.inductionOn with
  | tmul z X =>
    have h1 : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, LinearMap.smul_apply, map_smul]
    apply M.smul_mem
    have h2 := D.lieDerivative_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf X _
      (LieEquiv.apply_symm_apply _ _) φ
    have h3 := hM X _ hφ
    rw [h2] at h3
    exact h3
  | add y₁ y₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, map_add]
    exact M.add_mem h₁ h₂

omit [IsScalarTower ℚ K A] in
/-- An independent family of subspaces of forms with supremum everything is an internal
direct sum. -/
theorem isInternal_of_iSupIndep {T : Type} (W : T → Submodule ℂ Forms₁) (h1 : iSupIndep W)
    (h2 : iSup W = ⊤) : DirectSum.IsInternal W := by
  have h := @DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ℂ _ T _ Forms₁ _ _ W h1 h2
  exact h

set_option maxHeartbeats 1600000 in
/-- **Decomposition of the forms of trivial positive real character.** There is a family `V t`
of irreducible occurrences in the cuspidal spectrum `L²_cusp([GG])` such that the space of forms
of trivial positive real character is the internal direct sum of the preimages `W t` of the
`V t` under `Φ`; `Φ` maps `W t` onto the `K₀`-finite vectors of `V t`, which are dense in
`V t`; each `W t` is nonzero, stable under `K_∞`, `𝔤_ℂ` and `GG(𝔸_f)`, and has no stable
subspaces other than `0` and `W t`. -/
theorem exists_cuspidalDecomposition :
    ∃ (T : Type) (V : T → Submodule ℂ (Lp ℂ 2 μ₀)),
      (∀ t, Langlands.Analysis.IsIrreducibleSubrepresentation
          (canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG) (V t) ∧ V t ≤ S₀) ∧
      (∀ t, ((V t).comap Φ₁).map Φ₁ = V t ⊓ Fn₀) ∧
      (∀ t, (V t ⊓ Fn₀).topologicalClosure = V t) ∧
      DirectSum.IsInternal (fun t => (V t).comap Φ₁) ∧
      (∀ t, (V t).comap Φ₁ ≠ ⊥) ∧
      (∀ t (k : Kinf), ∀ φ ∈ (V t).comap Φ₁, κ₁ k φ ∈ (V t).comap Φ₁) ∧
      (∀ t (x : D.complexLieAlgebra), ∀ φ ∈ (V t).comap Φ₁, πA x φ ∈ (V t).comap Φ₁) ∧
      (∀ t (h : D.rationalInvolution.FiniteAdelicPoints), ∀ φ ∈ (V t).comap Φ₁,
        σA h φ ∈ (V t).comap Φ₁) ∧
      ∀ t (M : Submodule ℂ Forms₁), M ≤ (V t).comap Φ₁ →
        (∀ k : Kinf, ∀ φ ∈ M, κ₁ k φ ∈ M) →
        (∀ x : D.complexLieAlgebra, ∀ φ ∈ M, πA x φ ∈ M) →
        (∀ h : D.rationalInvolution.FiniteAdelicPoints, ∀ φ ∈ M, σA h φ ∈ M) →
        M = ⊥ ∨ M = (V t).comap Φ₁ := by
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := smoothChartedSpace ℚ GG hsmooth
  let := smoothLieGroup ℚ GG hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel ℚ d) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints ℚ GG) :=
    LieGroup.of_le (n := ∞) (by simp)
  have inj := D.cuspidalL2Map_injective' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
  obtain ⟨A, hA, hOrthogonal, hTotal, _⟩ :=
    canonicalFullAEL2CuspidalDiscreteDecomposition ℚ GG hPD hG
  have hOccurrence (a : A) : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ GG centralSplitTorusCharacter hG) a.val ∧ a.val ≤ S₀ := by
    obtain ⟨hSub, hNe, hClosed, hInv, hIrred⟩ := hA a.val a.property
    exact ⟨⟨hClosed, hNe, hInv, hIrred⟩, hSub⟩
  have hProp (a : A) := D.hilbertOccurrence_inf_finite hsmooth rho hPD hG hrho hN hK₀ a.val
    (hOccurrence a).1 (hOccurrence a).2
  have hmemC (φ : Forms₁) : Φ₁ φ ∈ C₁ := by
    rw [← D.range_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
    exact ⟨φ, rfl⟩
  have hmap (a : A) : (a.val.comap Φ₁).map Φ₁ = a.val ⊓ Fn₀ := by
    rw [Submodule.map_comap_eq, D.range_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
    apply le_antisymm
    · intro x hx
      exact ⟨hx.2, ((D.canonicalCuspidalImage_properties hsmooth rho hPD hG hrho hN hK₀).1
        hx.1).1.2⟩
    · intro x hx
      exact ⟨(hProp a).1.1 hx, hx.1⟩
  -- The internal decomposition, from the algebraic decomposition of the classical image.
  have hInternal : iSupIndep (fun a : A => a.val.comap Φ₁) ∧
      iSup (fun a : A => a.val.comap Φ₁) = ⊤ := by
    have hFamilyL : OrthogonalFamily ℂ (fun a : A => ↥a.val) (fun a => a.val.subtypeₗᵢ) := by
      apply OrthogonalFamily.of_pairwise
      intro a b hab
      exact hOrthogonal a.property b.property (fun e => hab (Subtype.ext e))
    refine ⟨fun a => ?_, ?_⟩
    · rw [Submodule.disjoint_def]
      intro φ h1 h2
      have hle : (⨆ (j : A) (_ : j ≠ a), j.val.comap Φ₁) ≤
          (⨆ (j : A) (_ : j ≠ a), j.val).comap Φ₁ :=
        iSup₂_le fun j hj =>
          Submodule.comap_mono (le_iSup₂ (f := fun (j : A) (_ : j ≠ a) => j.val) j hj)
      apply inj
      rw [map_zero]
      exact Submodule.disjoint_def.mp (hFamilyL.independent a) _ h1 (hle h2)
    let S := S₀
    let : CompleteSpace S := (isClosed_canonicalFullAEL2CuspidalSubmodule ℚ GG
      centralSplitTorusCharacter hPD hG).completeSpace_coe
    let P (a : A) : Submodule ℂ S := a.val.comap S.subtype
    have hClosed (a : A) : IsClosed (P a : Set S) :=
      (hOccurrence a).1.1.preimage continuous_subtype_val
    let (a : A) : CompleteSpace (P a) := (hClosed a).completeSpace_coe
    have hFamily : OrthogonalFamily ℂ (fun a => ↥(P a)) (fun a => (P a).subtypeₗᵢ) := by
      apply OrthogonalFamily.of_pairwise
      intro a b hab
      exact Submodule.IsOrtho.comap (𝕜 := ℂ) S.subtypeₗᵢ
        (hOrthogonal a.property b.property (fun e => hab (Subtype.ext e)))
    have hMap : (⨆ a, P a).map S.subtype = sSup A := by
      rw [Submodule.map_iSup, sSup_eq_iSup']
      exact iSup_congr fun a =>
        (Submodule.map_comap_subtype S a.val).trans (inf_eq_right.mpr (hOccurrence a).2)
    have hSum : IsHilbertSum ℂ (fun a => ↥(P a)) (fun a => (P a).subtypeₗᵢ) :=
      IsHilbertSum.mkInternal P hFamily (by
        intro v _
        change v ∈ closure (↑(⨆ a, P a) : Set S)
        rw [closure_subtype]
        change (v : Lp ℂ 2 μ₀) ∈ ((⨆ a, P a).map S.subtype).topologicalClosure
        rw [hMap, hTotal]
        exact v.property)
    have hPInvariant (a : A) (g : AdelicGroupPoints ℚ GG) (v : S) (hv : v ∈ P a) :
        (canonicalFullAEL2CuspidalSubrepresentation ℚ GG centralSplitTorusCharacter hPD hG
          ).toRepresentation g v ∈ P a :=
      (hOccurrence a).1.2.2.1 g v.val hv
    obtain ⟨hProjection, hDecompose, -⟩ :=
      groupSchemeCanonicalCuspidalAlgebraicDecomposition ℚ GG hPD hG K₀ hK₀ rho hN hrho
        hsmooth hcalc₀ A P hSum hPInvariant
    rw [eq_top_iff]
    intro φ _
    let z : S := ⟨Φ₁ φ, (D.cuspidalL2Map_mem_finite C hD hsmooth rho hPD hG hrho hN hK₀
      hK₀inf φ).1⟩
    obtain ⟨s, hs⟩ := hDecompose z (hmemC φ)
    have hψ (a : A) : ∃ ψ : Forms₁, Φ₁ ψ = (((P a).starProjection z : S) : Lp ℂ 2 μ₀) := by
      have h : (((P a).starProjection z : S) : Lp ℂ 2 μ₀) ∈ C₁ := hProjection a z (hmemC φ)
      rw [← D.range_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf] at h
      exact LinearMap.mem_range.mp h
    choose ψ hψ using hψ
    have hmemψ (a : A) : ψ a ∈ a.val.comap Φ₁ := by
      change Φ₁ (ψ a) ∈ a.val
      rw [hψ a]
      exact (P a).starProjection_apply_mem z
    have hsum : Φ₁ (∑ a ∈ s, ψ a) = Φ₁ φ := by
      rw [map_sum]
      have h' := congrArg S.subtype hs
      rw [map_sum] at h'
      exact (Finset.sum_congr rfl fun a _ => hψ a).trans h'
    rw [← inj hsum]
    exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a (hmemψ a)
  refine ⟨A, Subtype.val, hOccurrence, hmap, fun a => (hProp a).2,
    D.isInternal_of_iSupIndep C _ hInternal.1 hInternal.2,
    fun a hbot => ?_,
    fun a k φ hφ => ?_, fun a x φ hφ => ?_, fun a h φ hφ => ?_, fun a M hM hk hx hh => ?_⟩
  · apply (hProp a).1.2.2.1
    rw [← hmap a, hbot, Submodule.map_bot]
  · rw [D.mem_comap_cuspidalL2Map_iff C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf] at hφ ⊢
    rw [D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
    exact (hProp a).1.2.1.1 k _ hφ
  · rw [D.mem_comap_cuspidalL2Map_iff C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf] at hφ ⊢
    exact D.cuspidalL2Map_lie_mem C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf _
      (hProp a).1.2.1.2.2 x φ hφ
  · rw [D.mem_comap_cuspidalL2Map_iff C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf] at hφ ⊢
    have h' := D.cuspidalL2Map_finiteAction' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf
      (D.finiteAdelicPointsContinuousEquiv.symm h) φ
    rw [ContinuousMulEquiv.apply_symm_apply] at h'
    rw [← h']
    exact (hProp a).1.2.1.2.1 _ _ hφ
  · have hle : M.map Φ₁ ≤ a.val ⊓ Fn₀ := by
      rw [← hmap a]
      exact Submodule.map_mono hM
    have hstab1 : ∀ k : Kinf, ∀ v ∈ M.map Φ₁,
        R₀ (AdelicGroupPoints.ofInfinite ℚ GG k.val) v ∈ M.map Φ₁ := by
      rintro k _ ⟨φ, hφ, rfl⟩
      rw [← D.cuspidalL2Map_cuspidalKAction C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
      exact ⟨_, hk k φ hφ, rfl⟩
    have hstab2 : ∀ l : FiniteAdelicGroupPoints ℚ GG, ∀ v ∈ M.map Φ₁,
        R₀ (AdelicGroupPoints.ofFinite ℚ GG l) v ∈ M.map Φ₁ := by
      rintro l _ ⟨φ, hφ, rfl⟩
      rw [D.cuspidalL2Map_finiteAction' C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf]
      exact ⟨_, hh _ φ hφ, rfl⟩
    have hstab3 : ∀ X : smoothModel ℚ d, ∀ v ∈ M.map Φ₁,
        Langlands.Archimedean.lieDerivative 𝓘(ℝ, smoothModel ℚ d)
          ((R₀).comp (AdelicGroupPoints.ofInfinite ℚ GG).toMonoidHom) X v ∈ M.map Φ₁ := by
      rintro X _ ⟨φ, hφ, rfl⟩
      rw [D.lieDerivative_cuspidalL2Map C hD hsmooth rho hPD hG hrho hN hK₀ hK₀inf X
        ((D.complexAdelicLieEquiv C hsmooth).symm ((1 : ℂ) ⊗ₜ[ℝ] X))
        (LieEquiv.apply_symm_apply _ _) φ]
      exact ⟨_, hx _ φ hφ, rfl⟩
    rcases (hProp a).1.2.2.2 (M.map Φ₁) hle ⟨hstab1, hstab2, hstab3⟩ with h0 | h1
    · left
      exact Submodule.map_injective_of_injective inj (h0.trans (Submodule.map_bot _).symm)
    · right
      exact Submodule.map_injective_of_injective inj (h1.trans (hmap a).symm)

end Decomposition

end Langlands.Shimura.CentralSimpleUnitaryData
