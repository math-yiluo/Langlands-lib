import Langlands.Shimura.PEL.HarrisTaylorCMComponentTransport
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.Unitary.SimilitudeStabilizerChart
import Langlands.Shimura.Unitary.HarrisUnitarySmoothQuotient

/-! # Restriction of fixed-character forms to the actual compact real quotients -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra Filter
open scoped Classical ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.QuotientIntegration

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
local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis

/-- The real similitude point whose Harris matrix coordinate is `y`. -/
def cmHarrisRealPoint (y : Gℝ) : (σ).Points ℝ := (chart).symm y

theorem cmHarrisRealPoint_mul (y y' : Gℝ) :
    cmHarrisRealPoint D C (y * y') = cmHarrisRealPoint D C y * cmHarrisRealPoint D C y' :=
  (chart).symm.map_mul y y'

theorem cmHarrisRealPoint_chart (z : (σ).Points ℝ) : cmHarrisRealPoint D C (chart z) = z :=
  (chart).symm_apply_apply z

private theorem chart_symm_rational (γ : (σ).similitudes) :
    cmHarrisRealPoint D C (C.rationalMap γ) = (σ).diagonalPoints ℝ γ := by
  rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
  exact (chart).symm_apply_apply _

private theorem chart_symm_scalar (r : ℝˣ) :
    cmHarrisRealPoint D C (harrisSplitCentralScalar n I d r) = scalarPoint σ r := by
  apply (chart).injective
  change chart ((chart).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact ((D.realMatrixEquiv C).commutes (r : ℝ)).symm
  · rfl

variable (χ : positiveRealScalars →* ℂˣ)

local notation "Forms" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ
local notation "LevelForms(" U ")" => fixedVectors (R := ℂ)
  (V := D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ)
  (D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ)
    (inverseOpposite (U).obj).subgroup

private theorem fixedForm_finite_mul {U : SmallCMLevel D} (f : LevelForms(U))
    (k : (inverseOpposite U.obj).subgroup) (x : D.AdelicPoints) :
    f.1.1.1 (x.1, x.2 * k.val) = f.1.1.1 x := by
  have h := congrArg (fun φ : Forms => φ.1.1 x) (f.2 k)
  change (D.finiteTranslation k.1 (D.automorphicToSmooth C f.1.1)).1 x = f.1.1.1 x at h
  simp only [CentralSimpleUnitaryData.finiteTranslation_apply_coe] at h
  exact h

private theorem form_rational_mul (f : Forms) (γ : (σ).similitudes) (x : D.AdelicPoints) :
    f.1.1 (D.rationalDiagonal γ * x) = f.1.1 x := by
  obtain ⟨_, h, _⟩ := (D.mem_automorphicForms_iff C f.1.1).mp f.1.2
  exact h γ x

variable {U : SmallCMLevel D} (t : (HarrisRealGroup n (E →+* ℝ) (C.distinguished))) (g : (((D.rationalInvolution)).FiniteAdelicPoints))

/-- The value of a form in the real frame of a component. -/
def cmHarrisAutomorphicComponentFunction (f : Forms) (x : G¹) : ℂ :=
  f.1.1 (cmHarrisRealPoint D C (t * j x), g)

theorem continuous_cmHarrisAutomorphicComponentFunction (f : Forms) :
    Continuous (cmHarrisAutomorphicComponentFunction D C χ t g f) := by
  let : Fintype I := Fintype.ofFinite _
  let e := (D.realMatrixEquiv C).symm.toLinearEquiv.trans D.realCoordinates
  have hcoord : Continuous fun x : G¹ => D.realCoordinates (cmHarrisRealPoint D C (t * j x)).realElement := by
    change Continuous fun x : G¹ => e (t.1.1.val * x.1.val)
    exact e.toLinearMap.continuous_of_finiteDimensional.comp
      (continuous_const.mul (Units.continuous_val.comp continuous_subtype_val))
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨Ω, F₀, hΩ, hx, hF₀, hf⟩ :=
    D.smoothFunctions_isSmoothIn (D.automorphicToSmooth C f.1) g (cmHarrisRealPoint D C (t * j x))
  have hOpen := hΩ.mem_nhds hx
  have h := (hF₀.continuousOn.continuousAt hOpen).comp
    (f := fun y : G¹ => D.realCoordinates (cmHarrisRealPoint D C (t * j y)).realElement) (x := x)
    hcoord.continuousAt
  apply h.congr
  filter_upwards [hcoord.continuousAt.preimage_mem_nhds hOpen] with y hy
  exact (hf (cmHarrisRealPoint D C (t * j y)) hy).symm

private theorem cmHarrisAutomorphicComponentFunction_invariant (f : LevelForms(U))
    (δ : cmHarrisComponentLattice D C U t g) (x : G¹) :
    cmHarrisAutomorphicComponentFunction D C χ t g f.1 (δ.1 * x) =
      cmHarrisAutomorphicComponentFunction D C χ t g f.1 x := by
  obtain ⟨γ, hγ⟩ := δ.2
  have hγf := ((mem_cmHarrisRationalComponentGroup D U g γ.1).mp γ.2).1
  let k : (inverseOpposite U.obj).subgroup := ⟨g⁻¹ * (σ).finiteAdelicDiagonal γ.1 * g, hγf⟩
  have h₁ : t * j (δ.1 * x) = C.rationalMap γ.1 * (t * j x) := by
    rw [← hγ, _root_.map_mul, cmHarrisRealComponentMap_inclusion]
    group
  have h₂ : g * k.1 = (σ).finiteAdelicDiagonal γ.1 * g := by
    dsimp only [k]
    group
  unfold cmHarrisAutomorphicComponentFunction
  rw [h₁, cmHarrisRealPoint_mul, chart_symm_rational D C]
  let p : D.AdelicPoints := ((σ).diagonalPoints ℝ γ.1 * cmHarrisRealPoint D C (t * j x), g)
  calc
    f.1.1.1 p = f.1.1.1 (p.1, p.2 * k.1) := (fixedForm_finite_mul D C χ f k p).symm
    _ = f.1.1.1 (D.rationalDiagonal γ.1 * (cmHarrisRealPoint D C (t * j x), g)) := by
      change f.1.1.1 (_, g * k.1) = f.1.1.1 (_, (σ).finiteAdelicDiagonal γ.1 * g)
      rw [h₂]
      rfl
    _ = _ := form_rational_mul D C χ f.1 γ.1 _

/-- Restriction at the component representatives gives a family of continuous functions on
the compact real left quotients in the given component atlas. -/
def cmHarrisAutomorphicComponentRestriction (S : CMHarrisCompactComponents D C U) :
    LevelForms(U) →ₗ[ℂ] (∀ i : S.index,
      ContinuousMap (LeftQuotient
        (cmHarrisComponentLattice D C U (S.archimedean i) (S.finiteAdelic i))) ℂ) where
  toFun f i :=
    ⟨descend (cmHarrisComponentLattice D C U (S.archimedean i) (S.finiteAdelic i))
      (cmHarrisAutomorphicComponentFunction D C χ (S.archimedean i) (S.finiteAdelic i) f.1)
      (cmHarrisAutomorphicComponentFunction_invariant D C χ (S.archimedean i) (S.finiteAdelic i) f),
      by
        apply Continuous.quotient_lift
        exact continuous_cmHarrisAutomorphicComponentFunction D C χ
          (S.archimedean i) (S.finiteAdelic i) f.1⟩
  map_add' f f' := by
    funext i
    apply ContinuousMap.ext
    intro q
    exact Quotient.inductionOn' q fun _ => rfl
  map_smul' c f := by
    funext i
    apply ContinuousMap.ext
    intro q
    exact Quotient.inductionOn' q fun _ => rfl

/-- The actual transporter on a form in finite-adelic coordinates is left translation
in the real component frame, with the positive real character factor. -/
theorem cmHarrisAutomorphicComponentFunction_transport {V : SmallCMLevel D} (b : V ⟶ U)
    {t' : Gℝ} {g' : Gf}
    (c : CMHarrisComponentTransportData D C b t t' g g') (f : LevelForms(U)) (x : G¹) :
    f.1.1.1 (cmHarrisRealPoint D C (t * j x), g * ((cmHarrisInverseOppositeLevel D).map b).element) =
      (χ ⟨c.scalar, c.scalar_pos⟩ : ℂ) *
        cmHarrisAutomorphicComponentFunction D C χ t' g' f.1 (c.unitary * x) := by
  have h : t * j x = C.rationalMap c.rational * (t' * j (c.unitary * x)) *
      harrisSplitCentralScalar n I d c.scalar := by
    conv_lhs => rw [c.real_eq]
    rw [_root_.map_mul]
    have hc := (harrisSplitCentralScalar_commute n I d c.scalar (j x)).eq
    rw [mul_assoc (C.rationalMap c.rational * t' * j c.unitary), hc]
    group
  rw [c.finite_eq, h, cmHarrisRealPoint_mul, cmHarrisRealPoint_mul, chart_symm_rational D C, chart_symm_scalar D C]
  let p : D.AdelicPoints :=
    ((σ).diagonalPoints ℝ c.rational * cmHarrisRealPoint D C (t' * j (c.unitary * x)) *
      scalarPoint σ c.scalar, (σ).finiteAdelicDiagonal c.rational * g')
  let q : D.AdelicPoints :=
    (cmHarrisRealPoint D C (t' * j (c.unitary * x)) * scalarPoint σ c.scalar, g')
  calc
    f.1.1.1 (p.1, p.2 * c.finiteLevel.1) = f.1.1.1 p :=
      fixedForm_finite_mul D C χ f c.finiteLevel p
    _ = f.1.1.1 (D.rationalDiagonal c.rational * q) := by
      apply congrArg f.1.1.1
      exact Prod.ext (mul_assoc _ _ _) rfl
    _ = f.1.1.1 q := form_rational_mul D C χ f.1 c.rational q
    _ = _ := D.automorphicPositiveRealScalar_apply C χ f.1 ⟨c.scalar, c.scalar_pos⟩
      (cmHarrisRealPoint D C (t' * j (c.unitary * x)), g')

theorem cmHarrisAutomorphicComponentRestriction_injective (S : CMHarrisCompactComponents D C U) :
    Function.Injective (cmHarrisAutomorphicComponentRestriction D C χ S) := by
  intro f f' hh
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨i, ⟨c⟩⟩ := exists_cmHarrisComponentTransportData D C (𝟙 U) S (chart x.1) x.2
  have hf := cmHarrisAutomorphicComponentFunction_transport D C χ (chart x.1) x.2 (𝟙 U) c f 1
  have hf' := cmHarrisAutomorphicComponentFunction_transport D C χ (chart x.1) x.2 (𝟙 U) c f' 1
  simp only [_root_.map_one, mul_one, cmHarrisRealPoint_chart] at hf hf'
  rw [CategoryTheory.Functor.map_id, CompactOpenLevel.id_element, mul_one] at hf hf'
  change f.1.1.1 (x.1, x.2) = f'.1.1.1 (x.1, x.2)
  rw [hf, hf']
  congr 1
  exact congrArg (fun F => F i (leftQuotientMap _ c.unitary)) hh

section SmoothRestriction

local instance : Fintype I := Fintype.ofFinite I

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "Kc" => harrisUnitaryCompact n I d

private theorem contDiffAt_cmHarrisAutomorphicComponentFunction (f : Forms) (x : G¹) :
    ContDiffAt ℝ ∞ (fun Y : HarrisUnitaryLieModel n I d =>
      cmHarrisAutomorphicComponentFunction D C χ t g f (harrisUnitaryExp n I d Y * x)) 0 := by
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
    D.smoothFunctions_isSmoothIn (D.automorphicToSmooth C f.1) g (point 0)
  change coord 0 ∈ Ω at h₀
  have hOpen := hΩ.mem_nhds h₀
  refine ((hF₀.contDiffAt hOpen).comp 0 hcoord.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hcoord.continuous.continuousAt.preimage_mem_nhds hOpen] with Y hY
  exact hf (point Y) hY

local notation "Δ(" S "," i ")" => cmHarrisComponentLattice D C U ((S).archimedean i) ((S).finiteAdelic i)

/-- In the actual exponential charts the restricted automorphic functions are smooth. -/
def cmHarrisAutomorphicSmoothRestriction (S : CMHarrisCompactComponents D C U) :
    LevelForms(U) →ₗ[ℂ] (∀ i : S.index, harrisUnitarySmoothQuotient n I d (Δ(S, i))) where
  toFun f i := ⟨⇑(cmHarrisAutomorphicComponentRestriction D C χ S f i), fun x =>
    contDiffAt_cmHarrisAutomorphicComponentFunction D C χ (S.archimedean i) (S.finiteAdelic i) f.1 x⟩
  map_add' f f' := by
    funext i
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl
  map_smul' c f := by
    funext i
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl

theorem cmHarrisAutomorphicSmoothRestriction_injective (S : CMHarrisCompactComponents D C U) :
    Function.Injective (cmHarrisAutomorphicSmoothRestriction D C χ S) := by
  intro f f' h
  apply cmHarrisAutomorphicComponentRestriction_injective D C χ S
  funext i
  apply ContinuousMap.ext
  intro q
  exact congrArg (fun F : ∀ i' : S.index, harrisUnitarySmoothQuotient n I d (Δ(S, i')) =>
    (F i).1 q) h

local notation "compactInclusion" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)

/-- On each component the archimedean compact action is right translation by its norm-one
matrix coordinate. -/
theorem cmHarrisAutomorphicSmoothRestriction_compact (S : CMHarrisCompactComponents D C U)
    (k : Kc) (f : LevelForms(U)) (i : S.index) :
    cmHarrisAutomorphicSmoothRestriction D C χ S
        (D.automorphicCharacterLevelKAction C (D.positiveRealScalarStabilizer C) χ
          (D.positiveRealScalarStabilizer_commute C) (inverseOpposite U.obj).subgroup
          (compactInclusion k) f) i =
      harrisUnitarySmoothCompactAction n I d (Δ(S, i)) k
        (cmHarrisAutomorphicSmoothRestriction D C χ S f i) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun x => ?_
  change f.1.1.1 (cmHarrisRealPoint D C (S.archimedean i * j x) *
    (compactInclusion k).1, S.finiteAdelic i * 1) =
    f.1.1.1 (cmHarrisRealPoint D C (S.archimedean i * j (x * k.1)), S.finiteAdelic i)
  have hk : (compactInclusion k).1 = cmHarrisRealPoint D C (j k.1) := by
    rfl
  rw [mul_one (S.finiteAdelic i), hk, ← cmHarrisRealPoint_mul, mul_assoc, ← (j).map_mul]

end SmoothRestriction

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
