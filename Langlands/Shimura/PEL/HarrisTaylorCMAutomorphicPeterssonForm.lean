import Langlands.Shimura.PEL.HarrisTaylorCMAdelicNormOneQuotient
import Langlands.Shimura.PEL.HarrisTaylorCMComponentAutomorphicFunctions
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof
import Langlands.Automorphic.OperatorDeterminantSliceMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-!
# The Petersson form on automorphic forms with a positive real central character

An automorphic form `f` of the Harris similitude group, restricted to the norm-one adelic group
`G(𝔸)¹ ⊆ G(ℝ) × G(𝔸_f)`, is a continuous function on the quotient `G(ℚ) \ G(𝔸)¹`. When this
quotient is compact, integrating `f · conj g` against its invariant measure gives a sesquilinear
form `cmHarrisPeterssonForm` on the forms with a positive real central character `χ`. It is
definite (a form vanishing on `G(𝔸)¹` vanishes, by the central character), and every
`h ∈ G(𝔸_f)` acts on it by a similitude: `(h f)(x) = χ(r)⁻¹ f(x w)` for an element
`w = (r, h) ∈ G(𝔸)¹` with `r` a positive real scalar.

See `HarrisTaylorCMAutomorphicPeterssonForm.md`.
-/

noncomputable section

open NumberField _root_.Algebra Topology MeasureTheory Filter
open Langlands.Global
open scoped Classical NNReal ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution KottwitzReal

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
local notation "σ" => D.rationalInvolution
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "chart" => C.realSimilitudesEquiv D.totallyRealBasis
local notation "zs" => harrisSplitCentralScalar n I d

/-! ### Real points of rational and scalar matrix coordinates -/

theorem cmHarrisRealPoint_rationalMap (c : (σ).similitudes) :
    cmHarrisRealPoint D C (C.rationalMap c) = (σ).diagonalPoints ℝ c := by
  rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
  exact (chart).symm_apply_apply _

theorem cmHarrisRealPoint_splitCentralScalar (r : ℝˣ) :
    cmHarrisRealPoint D C (zs r) = scalarPoint σ r := by
  apply (chart).injective
  change chart ((chart).symm _) = _
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact ((D.realMatrixEquiv C).commutes (r : ℝ)).symm
  · rfl

/-! ### Normalizing the multiplier norm by a positive real scalar -/

theorem cmHarrisAdelicMultiplierNorm_splitCentralScalar (r : ℝˣ) :
    cmHarrisAdelicMultiplierNorm D C (zs r, 1) = (r : ℝ) ^ 2 := by
  rw [cmHarrisAdelicMultiplierNorm_apply]
  change |((r ^ 2 : ℝˣ) : ℝ)| *
    ((IdeleAbsoluteValue.finiteValue ℚ (AlgebraInvolution.Points.multiplier
      D.rationalInvolution (FiniteAdeles ℚ) 1) : ℝ≥0) : ℝ) = _
  rw [_root_.map_one, _root_.map_one, Units.val_pow_eq_pow_val, abs_of_nonneg (sq_nonneg _)]
  simp

theorem cmHarrisAdelicNormRoot_mem (p : Gℝ × Gf) :
    cmHarrisAdelicNormRoot D C p ∈ positiveRealScalars :=
  Real.sqrt_pos.mpr (inv_pos.mpr (cmHarrisAdelicMultiplierNorm_pos D C p))

/-- Multiplying the real component by the scalar `N(p)^{-1/2}` moves `p` into `G(𝔸)¹`. -/
theorem cmHarrisAdelicNormalize_mem (p : Gℝ × Gf) :
    (p.1 * zs (cmHarrisAdelicNormRoot D C p), p.2) ∈ cmHarrisAdelicNormOne D C := by
  rw [mem_cmHarrisAdelicNormOne]
  have h : (p.1 * zs (cmHarrisAdelicNormRoot D C p), p.2) =
      p * (zs (cmHarrisAdelicNormRoot D C p), 1) := Prod.ext rfl (mul_one _).symm
  have hpos := cmHarrisAdelicMultiplierNorm_pos D C p
  rw [h, _root_.map_mul, cmHarrisAdelicMultiplierNorm_splitCentralScalar]
  change cmHarrisAdelicMultiplierNorm D C p *
    (Real.sqrt (cmHarrisAdelicMultiplierNorm D C p)⁻¹) ^ 2 = 1
  rw [Real.sq_sqrt (inv_nonneg.mpr hpos.le), mul_inv_cancel₀ hpos.ne']

/-! ### Forms as functions on `G(ℝ) × G(𝔸_f)` -/

variable (χ : positiveRealScalars →* ℂˣ)

local notation "Forms" => D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ
local notation "σA" => D.automorphicCharacterFiniteAction C (D.positiveRealScalarStabilizer C) χ

/-- The value of a form at the adelic point with real matrix coordinate `p.1` and finite-adelic
component `p.2`. -/
def cmHarrisAdelicFormValue
    (f : D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ)
    (p : HarrisRealGroup n (E →+* ℝ) C.distinguished × D.rationalInvolution.FiniteAdelicPoints) :
    ℂ :=
  f.1.1 (cmHarrisRealPoint D C p.1, p.2)

theorem cmHarrisAdelicFormValue_chart (f : Forms) (a : D.AdelicPoints) :
    cmHarrisAdelicFormValue D C χ f (chart a.1, a.2) = f.1.1 a := by
  unfold cmHarrisAdelicFormValue
  dsimp only
  rw [cmHarrisRealPoint_chart]

/-- A form is continuous on `G(ℝ) × G(𝔸_f)`: smooth in the real variable and locally constant
in the finite-adelic variable. -/
theorem continuous_cmHarrisAdelicFormValue (f : Forms) :
    Continuous (cmHarrisAdelicFormValue D C χ f) := by
  obtain ⟨_, _, ⟨K, hK⟩, _⟩ := (D.mem_automorphicForms_iff C f.1.1).mp f.1.2
  let : Fintype I := Fintype.ofFinite _
  let e := (D.realMatrixEquiv C).symm.toLinearEquiv.trans D.realCoordinates
  have hcoord : Continuous fun y : Gℝ => D.realCoordinates (cmHarrisRealPoint D C y).realElement := by
    change Continuous fun y : Gℝ => e y.1.1.val
    exact e.toLinearMap.continuous_of_finiteDimensional.comp
      (Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val))
  have hreal (g : Gf) : Continuous fun y : Gℝ => f.1.1 (cmHarrisRealPoint D C y, g) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    obtain ⟨Ω, F₀, hΩ, hy, hF₀, hf⟩ :=
      D.smoothFunctions_isSmoothIn (D.automorphicToSmooth C f.1) g (cmHarrisRealPoint D C y)
    have hOpen := hΩ.mem_nhds hy
    have h := (hF₀.continuousOn.continuousAt hOpen).comp
      (f := fun y : Gℝ => D.realCoordinates (cmHarrisRealPoint D C y).realElement) (x := y)
      hcoord.continuousAt
    apply h.congr
    filter_upwards [hcoord.continuousAt.preimage_mem_nhds hOpen] with y' hy'
    exact (hf (cmHarrisRealPoint D C y') hy').symm
  apply continuous_iff_continuousAt.mpr
  rintro ⟨y₀, g₀⟩
  have hO : IsOpen ((fun g : Gf => g₀⁻¹ * g) ⁻¹' (K.subgroup : Set Gf)) :=
    K.openSubgroup.isOpen.preimage (continuous_const.mul continuous_id)
  have hmem : g₀ ∈ (fun g : Gf => g₀⁻¹ * g) ⁻¹' (K.subgroup : Set Gf) := by
    change g₀⁻¹ * g₀ ∈ K.subgroup
    rw [inv_mul_cancel]
    exact K.subgroup.one_mem
  have hev : (fun p : Gℝ × Gf => f.1.1 (cmHarrisRealPoint D C p.1, g₀)) =ᶠ[𝓝 (y₀, g₀)]
      cmHarrisAdelicFormValue D C χ f := by
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem)] with p hp
    have h := hK (g₀⁻¹ * p.2) hp (cmHarrisRealPoint D C p.1, g₀)
    rw [mul_inv_cancel_left] at h
    exact h.symm
  have hc : ContinuousAt (fun p : Gℝ × Gf => f.1.1 (cmHarrisRealPoint D C p.1, g₀)) (y₀, g₀) :=
    ((hreal g₀).comp continuous_fst).continuousAt
  exact hc.congr hev

theorem cmHarrisAdelicFormValue_diagonal_mul (f : Forms) (c : (σ).similitudes)
    (p : Gℝ × Gf) :
    cmHarrisAdelicFormValue D C χ f (cmHarrisAdelicDiagonal D C c * p) =
      cmHarrisAdelicFormValue D C χ f p := by
  obtain ⟨_, h, _⟩ := (D.mem_automorphicForms_iff C f.1.1).mp f.1.2
  unfold cmHarrisAdelicFormValue
  change f.1.1 (cmHarrisRealPoint D C (C.rationalMap c * p.1),
    (σ).finiteAdelicDiagonal c * p.2) = _
  rw [cmHarrisRealPoint_mul, cmHarrisRealPoint_rationalMap]
  exact h c (cmHarrisRealPoint D C p.1, p.2)

/-- Positive real scalars in the real component act through the central character. -/
theorem cmHarrisAdelicFormValue_scalar (f : Forms) (p : Gℝ × Gf) (r : ℝˣ)
    (hr : r ∈ positiveRealScalars) :
    cmHarrisAdelicFormValue D C χ f (p.1 * zs r, p.2) =
      (χ ⟨r, hr⟩ : ℂ) * cmHarrisAdelicFormValue D C χ f p := by
  unfold cmHarrisAdelicFormValue
  dsimp only
  rw [cmHarrisRealPoint_mul, cmHarrisRealPoint_splitCentralScalar]
  exact D.automorphicPositiveRealScalar_apply C χ f ⟨r, hr⟩ (cmHarrisRealPoint D C p.1, p.2)

/-- The finite-adelic action is right translation in the finite-adelic component. -/
theorem cmHarrisAdelicFormValue_finiteAction (f : Forms) (h : Gf) (p : Gℝ × Gf) :
    cmHarrisAdelicFormValue D C χ (σA h f) p = cmHarrisAdelicFormValue D C χ f (p.1, p.2 * h) := by
  unfold cmHarrisAdelicFormValue
  change (D.finiteTranslation h (D.automorphicToSmooth C f.1)).1
    (cmHarrisRealPoint D C p.1, p.2) = _
  rw [CentralSimpleUnitaryData.finiteTranslation_apply_coe]
  rfl

/-- Two forms agreeing on `G(𝔸)¹` are equal. -/
theorem cmHarrisAdelicForm_ext (f g : Forms)
    (h : ∀ x ∈ cmHarrisAdelicNormOne D C,
      cmHarrisAdelicFormValue D C χ f x = cmHarrisAdelicFormValue D C χ g x) : f = g := by
  apply Subtype.ext
  apply Subtype.ext
  funext a
  let p : Gℝ × Gf := (chart a.1, a.2)
  have hp := h _ (cmHarrisAdelicNormalize_mem D C p)
  rw [cmHarrisAdelicFormValue_scalar D C χ f p _ (cmHarrisAdelicNormRoot_mem D C p),
    cmHarrisAdelicFormValue_scalar D C χ g p _ (cmHarrisAdelicNormRoot_mem D C p),
    cmHarrisAdelicFormValue_chart, cmHarrisAdelicFormValue_chart] at hp
  exact mul_left_cancel₀ (Units.ne_zero _) hp

/-! ### The quotient `G(ℚ) \ G(𝔸)¹` -/

local notation "Γ₁" => cmHarrisAdelicRationalLattice D C
local notation "Q₁" => LeftCosetSpace (cmHarrisAdelicRationalLattice D C)

/-- The restriction of a form to `G(𝔸)¹`, as a continuous function on `G(ℚ) \ G(𝔸)¹`. -/
def cmHarrisNormOneQuotientFunction :
    D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ →ₗ[ℂ]
      C(LeftCosetSpace (cmHarrisAdelicRationalLattice D C), ℂ) where
  toFun f := ⟨LeftCosetSpace.lift _ (fun x => cmHarrisAdelicFormValue D C χ f x.1)
      (fun γ x => by
        obtain ⟨c, hc⟩ := γ.2
        have hc' : cmHarrisAdelicDiagonal D C c = γ.1.1 := hc
        change cmHarrisAdelicFormValue D C χ f (γ.1.1 * x.1) = _
        rw [← hc']
        exact cmHarrisAdelicFormValue_diagonal_mul D C χ f c x.1),
    by
      rw [LeftCosetSpace.continuous_iff]
      exact (continuous_cmHarrisAdelicFormValue D C χ f).comp continuous_subtype_val⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro q
    exact Quotient.inductionOn' q fun _ => rfl
  map_smul' c f := by
    apply ContinuousMap.ext
    intro q
    exact Quotient.inductionOn' q fun _ => rfl

theorem cmHarrisNormOneQuotientFunction_mk (f : Forms) (x : cmHarrisAdelicNormOne D C) :
    cmHarrisNormOneQuotientFunction D C χ f (LeftCosetSpace.mk Γ₁ x) =
      cmHarrisAdelicFormValue D C χ f x.1 := rfl

theorem cmHarrisNormOneQuotientFunction_injective :
    Function.Injective (cmHarrisNormOneQuotientFunction D C χ) := by
  intro f g hfg
  apply cmHarrisAdelicForm_ext D C χ f g
  intro x hx
  exact congrArg (fun F : C(Q₁, ℂ) => F (LeftCosetSpace.mk Γ₁ ⟨x, hx⟩)) hfg

/-- The finite-adelic action becomes right translation on `G(ℚ) \ G(𝔸)¹` by the norm-one
element `(r, h)`, `r = ‖ν(h)‖_f^{-1/2}`, up to the central character value `χ(r)⁻¹`. -/
theorem cmHarrisNormOneQuotientFunction_finiteAction (f : Forms) (h : Gf) :
    cmHarrisNormOneQuotientFunction D C χ (σA h f) =
      ((χ ⟨cmHarrisAdelicNormRoot D C (1, h), cmHarrisAdelicNormRoot_mem D C (1, h)⟩ : ℂˣ)⁻¹ :
        ℂ) • (cmHarrisNormOneQuotientFunction D C χ f).comp
          ⟨LeftCosetSpace.rightTranslate Γ₁ ⟨_, cmHarrisAdelicNormalize_mem D C (1, h)⟩,
            LeftCosetSpace.continuous_rightTranslate _ _⟩ := by
  apply ContinuousMap.ext
  intro q
  refine Quotient.inductionOn' q fun x => ?_
  rw [ContinuousMap.smul_apply, ContinuousMap.comp_apply, smul_eq_mul]
  change cmHarrisAdelicFormValue D C χ (σA h f) x.1 =
    _ * cmHarrisAdelicFormValue D C χ f (x.1 * (((1 : Gℝ), h).1 *
      zs (cmHarrisAdelicNormRoot D C (1, h)), ((1 : Gℝ), h).2))
  have hx : x.1 * (((1 : Gℝ), h).1 * zs (cmHarrisAdelicNormRoot D C (1, h)), ((1 : Gℝ), h).2) =
      ((x.1.1, x.1.2 * h).1 * zs (cmHarrisAdelicNormRoot D C (1, h)), (x.1.1, x.1.2 * h).2) :=
    Prod.ext (by
        change x.1.1 * (1 * zs (cmHarrisAdelicNormRoot D C (1, h))) =
          x.1.1 * zs (cmHarrisAdelicNormRoot D C (1, h))
        rw [one_mul]) rfl
  rw [cmHarrisAdelicFormValue_finiteAction, hx, cmHarrisAdelicFormValue_scalar D C χ f _ _ (cmHarrisAdelicNormRoot_mem D C (1, h)),
    ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul]

/-! ### The invariant measure and the Petersson form -/

theorem cmHarrisAdelicRationalLattice_isClosed :
    IsClosed ((cmHarrisAdelicRationalLattice D C : Subgroup (cmHarrisAdelicNormOne D C)) :
      Set (cmHarrisAdelicNormOne D C)) :=
  (cmHarrisAdelicRationalLattice D C).isClosed_of_isDiscrete
    (isDiscrete_cmHarrisAdelicRationalLattice D C)

instance cmHarrisNormOneQuotient_borelSpace :
    BorelSpace (LeftCosetSpace (cmHarrisAdelicRationalLattice D C)) :=
  haveI := cmHarrisAdelicRationalLattice_isClosed D C
  LeftCosetSpace.quotient_borelSpace _

/-- The quotient of the Haar measure of `G(𝔸)¹` on `G(ℚ) \ G(𝔸)¹`. -/
abbrev cmHarrisNormOneQuotientMeasure :
    Measure (LeftCosetSpace (cmHarrisAdelicRationalLattice D C)) :=
  LeftCosetSpace.haarQuotientMeasure (cmHarrisAdelicRationalLattice D C)
    (isDiscrete_cmHarrisAdelicRationalLattice D C)

local notation "μ₁" => cmHarrisNormOneQuotientMeasure D C

instance cmHarrisNormOneQuotientMeasure_isOpenPosMeasure : (μ₁).IsOpenPosMeasure :=
  LeftCosetSpace.isOpenPosMeasure_discreteQuotientMeasure _ _ Measure.haar

section Compact

variable [CompactSpace (LeftCosetSpace (cmHarrisAdelicRationalLattice D C))]

instance cmHarrisNormOneQuotientMeasure_isFiniteMeasure : IsFiniteMeasure μ₁ := by
  let : IsLocallyFiniteMeasure μ₁ :=
    LeftCosetSpace.isLocallyFiniteMeasure_haarQuotientMeasure _ _
  let : IsFiniteMeasureOnCompacts μ₁ :=
    @isFiniteMeasureOnCompacts_of_isLocallyFiniteMeasure _ _ _ μ₁ this
  exact CompactSpace.isFiniteMeasure

/-- Right translations preserve the quotient measure: `G(𝔸)¹` is unimodular, having a compact
quotient by a discrete subgroup. -/
theorem cmHarrisNormOneQuotientMeasure_rightTranslate (w : cmHarrisAdelicNormOne D C) :
    MeasurePreserving (LeftCosetSpace.rightTranslate Γ₁ w) μ₁ μ₁ := by
  let : (Measure.haar : Measure (cmHarrisAdelicNormOne D C)).IsMulRightInvariant :=
    compactDiscreteQuotientHaarRightInvariant _ Γ₁ (isDiscrete_cmHarrisAdelicRationalLattice D C)
      inferInstance
  exact LeftCosetSpace.measurePreserving_rightTranslate_haarQuotientMeasure _ _ w

/-- The restriction to `G(𝔸)¹` as an element of `L²(G(ℚ) \ G(𝔸)¹)`. -/
def cmHarrisNormOneL2 :
    D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ →ₗ[ℂ]
      Lp ℂ 2 (cmHarrisNormOneQuotientMeasure D C) :=
  (ContinuousMap.toLp 2 μ₁ ℂ).toLinearMap.comp (cmHarrisNormOneQuotientFunction D C χ)

theorem cmHarrisNormOneL2_injective : Function.Injective (cmHarrisNormOneL2 D C χ) :=
  (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ₁).comp
    (cmHarrisNormOneQuotientFunction_injective D C χ)

theorem cmHarrisNormOneL2_finiteAction (f : Forms) (h : Gf) :
    cmHarrisNormOneL2 D C χ (σA h f) =
      ((χ ⟨cmHarrisAdelicNormRoot D C (1, h), cmHarrisAdelicNormRoot_mem D C (1, h)⟩ : ℂˣ)⁻¹ :
        ℂ) • Lp.compMeasurePreservingₗᵢ ℂ
          (LeftCosetSpace.rightTranslate Γ₁ ⟨_, cmHarrisAdelicNormalize_mem D C (1, h)⟩)
          (cmHarrisNormOneQuotientMeasure_rightTranslate D C _) (cmHarrisNormOneL2 D C χ f) := by
  let w : cmHarrisAdelicNormOne D C := ⟨_, cmHarrisAdelicNormalize_mem D C (1, h)⟩
  have hw := cmHarrisNormOneQuotientMeasure_rightTranslate D C w
  let T : C(Q₁, Q₁) := ⟨LeftCosetSpace.rightTranslate Γ₁ w,
    LeftCosetSpace.continuous_rightTranslate _ _⟩
  have hT : ContinuousMap.toLp 2 μ₁ ℂ ((cmHarrisNormOneQuotientFunction D C χ f).comp T) =
      Lp.compMeasurePreservingₗᵢ ℂ (LeftCosetSpace.rightTranslate Γ₁ w) hw
        (ContinuousMap.toLp 2 μ₁ ℂ (cmHarrisNormOneQuotientFunction D C χ f)) := by
    apply Lp.ext
    have h1 : ⇑(cmHarrisNormOneQuotientFunction D C χ f) =ᵐ[μ₁]
        ⇑(ContinuousMap.toLp 2 μ₁ ℂ (cmHarrisNormOneQuotientFunction D C χ f)) :=
      (ContinuousMap.coeFn_toLp (p := 2) μ₁ (𝕜 := ℂ) _).symm
    have h2 : ⇑(cmHarrisNormOneQuotientFunction D C χ f) ∘ LeftCosetSpace.rightTranslate Γ₁ w
        =ᵐ[μ₁] ⇑(ContinuousMap.toLp 2 μ₁ ℂ (cmHarrisNormOneQuotientFunction D C χ f)) ∘
          LeftCosetSpace.rightTranslate Γ₁ w :=
      hw.quasiMeasurePreserving.ae_eq_comp h1
    refine (ContinuousMap.coeFn_toLp (p := 2) μ₁ (𝕜 := ℂ) _).trans (h2.trans ?_)
    exact (Lp.coeFn_compMeasurePreserving _ hw).symm
  change ContinuousMap.toLp 2 μ₁ ℂ (cmHarrisNormOneQuotientFunction D C χ (σA h f)) = _
  rw [cmHarrisNormOneQuotientFunction_finiteAction, map_smul]
  exact congrArg _ hT

/-- **The Petersson form** `⟨f, g⟩ = ∫_{G(ℚ) \ G(𝔸)¹} f · conj g`, linear in `f` and
conjugate-linear in `g`. -/
def cmHarrisPeterssonForm :
    D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ →ₗ[ℂ]
      D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ →ₗ⋆[ℂ] ℂ where
  toFun f := (innerSLFlip ℂ (cmHarrisNormOneL2 D C χ f)).toLinearMap.comp
    (cmHarrisNormOneL2 D C χ)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    change ⟪cmHarrisNormOneL2 D C χ x, cmHarrisNormOneL2 D C χ (f + g)⟫_ℂ = _
    rw [map_add, inner_add_right]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    change ⟪cmHarrisNormOneL2 D C χ x, cmHarrisNormOneL2 D C χ (c • f)⟫_ℂ = _
    rw [map_smul, inner_smul_right]
    rfl

theorem cmHarrisPeterssonForm_apply (f g : Forms) :
    cmHarrisPeterssonForm D C χ f g =
      ⟪cmHarrisNormOneL2 D C χ g, cmHarrisNormOneL2 D C χ f⟫_ℂ := rfl

/-- The Petersson form is definite. -/
theorem cmHarrisPeterssonForm_definite (f : Forms) (h : cmHarrisPeterssonForm D C χ f f = 0) :
    f = 0 := by
  apply cmHarrisNormOneL2_injective D C χ
  rw [map_zero]
  exact inner_self_eq_zero.mp h

/-- Every element of `G(𝔸_f)` acts on the Petersson form by a similitude. -/
theorem cmHarrisPeterssonForm_finiteAction (h : Gf) (f g : Forms) :
    cmHarrisPeterssonForm D C χ (σA h f) (σA h g) =
      (conj ((χ ⟨cmHarrisAdelicNormRoot D C (1, h), cmHarrisAdelicNormRoot_mem D C (1, h)⟩ :
        ℂˣ)⁻¹ : ℂ) *
        ((χ ⟨cmHarrisAdelicNormRoot D C (1, h), cmHarrisAdelicNormRoot_mem D C (1, h)⟩ :
          ℂˣ)⁻¹ : ℂ)) * cmHarrisPeterssonForm D C χ f g := by
  rw [cmHarrisPeterssonForm_apply, cmHarrisPeterssonForm_apply,
    cmHarrisNormOneL2_finiteAction, cmHarrisNormOneL2_finiteAction, inner_smul_left,
    inner_smul_right, LinearIsometry.inner_map_map, mul_assoc]

end Compact

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
