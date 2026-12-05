import Langlands.Shimura.PEL.HarrisTaylorCMComponentDifferential
import Langlands.Shimura.Unitary.HarrisUnitarySmoothLieAction

/-! # Restriction of fixed-level automorphic forms to an arbitrary real slice

For every real frame `t` and finite-adelic point `g`, restriction `x ↦ f(t x, g)` sends a
fixed-character automorphic form fixed by a level to a smooth function on the left quotient of
the norm-one group by the component lattice of `(t, g)`. The restriction intertwines the
norm-one compact action and the complexified norm-one Lie action. At the representatives of a
component atlas it is the Library's `cmHarrisAutomorphicSmoothRestriction`.
-/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct Matrix.Norms.Operator ContDiff

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Shimura

open Langlands.QuotientIntegration

section LieActionUniqueness

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  (Δ : Subgroup (HarrisUnitaryGroup n I d))

/-- The two complexified Lie actions on smooth functions on `Δ \ G¹` agree: both
differentiate right translation along the exponential curves of the real Lie model, and the
real Lie model spans the complexified Lie algebra. -/
theorem harrisUnitarySmoothDifferential_eq_lieAction :
    harrisUnitarySmoothDifferential Δ = harrisUnitarySmoothLieAction Δ := by
  have key (Y : HarrisUnitaryLieModel n I d) :
      harrisUnitarySmoothDifferential Δ
          (HarrisUnitaryLieAlgebra.mk (Y : I → Matrix (Fin n) (Fin n) ℂ)) =
        harrisUnitarySmoothLieAction Δ
          (HarrisUnitaryLieAlgebra.mk (Y : I → Matrix (Fin n) (Fin n) ℂ)) := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext q
    exact (isHarrisUnitarySmoothQuotientDifferential Δ _ _ (isHarrisUnitaryTangent_exp Y) f
      q).unique (isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction (Δ := Δ)
        _ _ (isHarrisUnitaryTangent_exp Y) f q)
  apply LieHom.ext
  intro X
  have hX : X ∈ Submodule.span ℂ {X : HarrisUnitaryLieAlgebra n I |
      X.matrices ∈ (HarrisUnitaryLieModel n I d : Submodule ℝ (I → Matrix (Fin n) (Fin n) ℂ))} :=
    (harrisUnitaryLieModel_span (d := d)).symm ▸ Submodule.mem_top
  induction hX using Submodule.span_induction with
  | mem x hx => exact key ⟨x.matrices, hx⟩
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul a x _ hx => simp only [map_smul, hx]

end LieActionUniqueness

namespace PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal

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
local notation "ι" => harrisUnitaryLieInclusion n I
local notation "inc" => (D.complexLieChartEquiv C).symm.toLieHom.comp ι

local instance cmHarrisSliceFintypeEmb : Fintype I := Fintype.ofFinite I

variable (χ : positiveRealScalars →* ℂˣ) {U : SmallCMLevel D}

local notation "z" => D.positiveRealScalarStabilizer C
local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Forms" => fixedVectors (R := ℂ) (V := D.automorphicCharacterForms C z χ)
  (D.automorphicCharacterFiniteAction C z χ) Kf
local notation "πf" => D.automorphicCharacterLevelLieAction C z χ
  (D.positiveRealScalarStabilizer_ad C) Kf
local notation "ρf" => D.automorphicCharacterLevelKAction C z χ
  (D.positiveRealScalarStabilizer_commute C) Kf
local notation "compactInclusion" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)

variable (t : HarrisRealGroup n (E →+* ℝ) C.distinguished)
  (g : D.rationalInvolution.FiniteAdelicPoints)

local notation "Δ" => cmHarrisComponentLattice D C U t g

omit [IsCMField F] in
/-- A form fixed by the level is right invariant under the level. -/
theorem cmHarrisFixedForm_finite_mul (f : Forms) (k : Kf) (x : D.AdelicPoints) :
    f.1.1.1 (x.1, x.2 * k.val) = f.1.1.1 x := by
  have h := congrArg (fun φ : D.automorphicCharacterForms C z χ => φ.1.1 x) (f.2 k)
  change (D.finiteTranslation k.1 (D.automorphicToSmooth C f.1.1)).1 x = f.1.1.1 x at h
  simp only [CentralSimpleUnitaryData.finiteTranslation_apply_coe] at h
  exact h

omit [IsCMField F] [Module.Finite ℚ A] in
/-- An automorphic form is left invariant under the rational points. -/
theorem cmHarrisForm_rational_mul (f : D.automorphicCharacterForms C z χ)
    (γ : (σ).similitudes) (x : D.AdelicPoints) :
    f.1.1 (D.rationalDiagonal γ * x) = f.1.1 x := by
  obtain ⟨_, h, _⟩ := (D.mem_automorphicForms_iff C f.1.1).mp f.1.2
  exact h γ x

omit [IsCMField F] [Module.Finite ℚ A] in
private theorem chart_symm_rational' (γ : (σ).similitudes) :
    cmHarrisRealPoint D C (C.rationalMap γ) = (σ).diagonalPoints ℝ γ := by
  rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
  exact (C.realSimilitudesEquiv D.totallyRealBasis).symm_apply_apply _

/-- The slice function of a level-fixed form is invariant under the component lattice. -/
theorem cmHarrisSliceFunction_invariant (f : Forms) (δ : Δ) (x : G¹) :
    cmHarrisAutomorphicComponentFunction D C χ t g f.1 (δ.1 * x) =
      cmHarrisAutomorphicComponentFunction D C χ t g f.1 x := by
  obtain ⟨γ, hγ⟩ := δ.2
  have hγf := ((mem_cmHarrisRationalComponentGroup D U g γ.1).mp γ.2).1
  let k : Kf := ⟨g⁻¹ * (σ).finiteAdelicDiagonal γ.1 * g, hγf⟩
  have h₁ : t * j (δ.1 * x) = C.rationalMap γ.1 * (t * j x) := by
    rw [← hγ, _root_.map_mul, cmHarrisRealComponentMap_inclusion]
    group
  have h₂ : g * k.1 = (σ).finiteAdelicDiagonal γ.1 * g := by
    dsimp only [k]
    group
  unfold cmHarrisAutomorphicComponentFunction
  rw [h₁, cmHarrisRealPoint_mul, chart_symm_rational' D C]
  let p : D.AdelicPoints := ((σ).diagonalPoints ℝ γ.1 * cmHarrisRealPoint D C (t * j x), g)
  calc
    f.1.1.1 p = f.1.1.1 (p.1, p.2 * k.1) := (cmHarrisFixedForm_finite_mul D C χ f k p).symm
    _ = f.1.1.1 (D.rationalDiagonal γ.1 * (cmHarrisRealPoint D C (t * j x), g)) := by
      change f.1.1.1 (_, g * k.1) = f.1.1.1 (_, (σ).finiteAdelicDiagonal γ.1 * g)
      rw [h₂]
      rfl
    _ = _ := cmHarrisForm_rational_mul D C χ f.1 γ.1 _

omit [IsCMField F] [Module.Finite ℚ A] in
/-- In the exponential chart at every point, the slice function of a form is smooth. -/
theorem contDiffAt_cmHarrisSliceFunction (f : D.automorphicCharacterForms C z χ) (x : G¹) :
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

/-- Restriction of level-fixed forms of character `χ` to the slice `x ↦ f(t x, g)`, as smooth
functions on the left quotient of the norm-one group by the component lattice of `(t, g)`. -/
def cmHarrisSliceRestriction : Forms →ₗ[ℂ] harrisUnitarySmoothQuotient n I d Δ where
  toFun f := ⟨descend Δ (cmHarrisAutomorphicComponentFunction D C χ t g f.1)
      (cmHarrisSliceFunction_invariant D C χ t g f),
    fun x => contDiffAt_cmHarrisSliceFunction D C χ t g f.1 x⟩
  map_add' f f' := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl
  map_smul' c f := by
    apply Subtype.ext
    funext q
    exact Quotient.inductionOn' q fun _ => rfl

theorem cmHarrisSliceRestriction_apply (f : Forms) (x : G¹) :
    (cmHarrisSliceRestriction D C χ t g f).val (leftQuotientMap Δ x) =
      f.1.1.1 (cmHarrisRealPoint D C (t * j x), g) :=
  rfl

/-- At the representatives of a component atlas, the slice restriction is the Library's
component restriction. -/
theorem cmHarrisSliceRestriction_eq (S : CMHarrisCompactComponents D C U) (i : S.index)
    (f : Forms) :
    cmHarrisSliceRestriction D C χ (S.archimedean i) (S.finiteAdelic i) f =
      cmHarrisAutomorphicSmoothRestriction D C χ S f i :=
  rfl

/-- The slice restriction intertwines the compact action with right translation. -/
theorem cmHarrisSliceRestriction_compact (k : Kc) (f : Forms) :
    cmHarrisSliceRestriction D C χ t g (ρf (compactInclusion k) f) =
      harrisUnitarySmoothCompactAction n I d Δ k (cmHarrisSliceRestriction D C χ t g f) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun x => ?_
  change f.1.1.1 (cmHarrisRealPoint D C (t * j x) *
    (compactInclusion k).1, g * 1) =
    f.1.1.1 (cmHarrisRealPoint D C (t * j (x * k.1)), g)
  have hk : (compactInclusion k).1 = cmHarrisRealPoint D C (j k.1) := by
    rfl
  rw [mul_one g, hk, ← cmHarrisRealPoint_mul, mul_assoc, ← (j).map_mul]

private theorem cmHarrisSliceRestriction_lie_real (Y : HarrisUnitaryLieModel n I d) (f : Forms) :
    cmHarrisSliceRestriction D C χ t g (πf (inc (HarrisUnitaryLieAlgebra.mk (Y : M))) f) =
      harrisUnitarySmoothDifferential Δ (HarrisUnitaryLieAlgebra.mk (Y : M))
        (cmHarrisSliceRestriction D C χ t g f) := by
  have hval (a : Forms) (u : G¹) :
      (cmHarrisSliceRestriction D C χ t g a).val (leftQuotientMap Δ u) =
        a.1.1.1 (cmHarrisRealPoint D C (t * j u), g) := rfl
  have hLie (X : D.realLieAlgebra) (x : D.rationalInvolution.Points ℝ) :
      (πf ((1 : ℂ) ⊗ₜ[ℝ] X) f).1.1.1 (x, g) =
        D.rightDerivative C X (fun y => f.1.1.1 (y, g)) x := by
    change (D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] X) (D.automorphicToSmooth C f.1.1)).val (x, g) = _
    rw [D.smoothLie_tmul C, one_smul]
    rfl
  obtain ⟨X, hX, hExp⟩ := cmHarris_pointsExp_normOne D C Y
  rw [harrisUnitarySmoothDifferential_real]
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun u => ?_
  change (cmHarrisSliceRestriction D C χ t g
      (πf (inc (HarrisUnitaryLieAlgebra.mk (Y : M))) f)).val (leftQuotientMap _ u) = _
  rw [hval, LieHom.comp_apply, LieEquiv.coe_toLieHom, hX, hLie,
    harrisUnitaryRealRightAction_apply]
  unfold CentralSimpleUnitaryData.rightDerivative harrisUnitaryRealRightDerivative
  congr 1
  funext s
  change f.1.1.1 (cmHarrisRealPoint D C (t * j u) * D.pointsExp C (s • X), g) =
    (cmHarrisSliceRestriction D C χ t g f).val
      (leftQuotientMap Δ (u * harrisUnitaryExp n I d (s • Y)))
  rw [hval, _root_.map_mul, ← mul_assoc, ← hExp, cmHarrisRealPoint_mul D C (t * j u),
    cmHarrisRealPoint_chart]

/-- The slice restriction intertwines the complexified norm-one Lie action. -/
theorem cmHarrisSliceRestriction_lie (X : HarrisUnitaryLieAlgebra n I) (f : Forms) :
    cmHarrisSliceRestriction D C χ t g (πf (inc X) f) =
      harrisUnitarySmoothLieAction Δ X (cmHarrisSliceRestriction D C χ t g f) := by
  rw [← harrisUnitarySmoothDifferential_eq_lieAction]
  obtain ⟨Y, Z, rfl⟩ : ∃ Y Z : HarrisUnitaryLieModel n I d, X = HarrisUnitaryLieAlgebra.mk (Y : M) +
      (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
    exists_harrisUnitaryRealDirections X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    cmHarrisSliceRestriction_lie_real D C χ t g]

end PEL.HarrisTaylorCMWeilLevel

end Langlands.Shimura
