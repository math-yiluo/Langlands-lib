import Langlands.Shimura.PEL.HarrisTaylorCMComponentDifferential
import Langlands.Shimura.PEL.HarrisTaylorCMAutomorphicPeterssonForm
import Langlands.Shimura.Unitary.SimilitudeRationalSmoothFunctions
import Langlands.Shimura.LevelRelativeCohomologyIntertwiner

/-! # Restriction of smooth fixed-character functions to compact components -/

noncomputable section

open CategoryTheory NumberField _root_.Algebra Filter
open scoped Classical ContDiff TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open CompactOpenLevel AlgebraInvolution LevelHecke KottwitzReal
open Langlands.Archimedean Langlands.QuotientIntegration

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
  (χ : positiveRealScalars →* ℂˣ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup n I d
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "j" => (harrisArchimedeanInvolution n I d).unitaryInclusion
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C

/-- Smooth rational-invariant functions with the prescribed real scalar character
and finite level. -/
abbrev CMHarrisSmoothLevel (H : Subgroup Gf) :=
  fixedVectors (D.rationalCharacterFiniteAction C z χ) H

/-- Right translation by the archimedean stabilizer on the smooth level space. -/
abbrev cmHarrisSmoothLevelKAction (H : Subgroup Gf) :=
  fixedLevelGroupAction H (D.rationalCharacterKAction C z χ hz)
    (D.rationalCharacterFiniteAction_commute_k C z χ hz)

/-- Right differentiation on the smooth level space. -/
abbrev cmHarrisSmoothLevelLieAction (H : Subgroup Gf) :=
  fixedLevelLieAction H (D.rationalCharacterLieAction C z χ had)
    (D.rationalCharacterFiniteAction_commute_lie C z χ had)

theorem cmHarrisSmoothLevel_rational {H : Subgroup Gf}
    (f : CMHarrisSmoothLevel D C χ H) (γ : (σ).similitudes) (p : D.AdelicPoints) :
    f.1.1.1 (D.rationalDiagonal γ * p) = f.1.1.1 p :=
  D.rationalToSmooth_mem f.1.1 γ p

theorem cmHarrisSmoothLevel_finite {H : Subgroup Gf}
    (f : CMHarrisSmoothLevel D C χ H) (k : H) (p : D.AdelicPoints) :
    f.1.1.1 (p.1, p.2 * k.val) = f.1.1.1 p := by
  have h := congrArg (fun v : D.rationalCharacterFunctions C z χ => v.1.1 p) (f.2 k)
  change (D.finiteTranslation k.val (D.rationalToSmooth f.1.1)).val p = _ at h
  rwa [CentralSimpleUnitaryData.finiteTranslation_apply_coe] at h

theorem cmHarrisSmoothLevel_scalar {H : Subgroup Gf}
    (f : CMHarrisSmoothLevel D C χ H) (a : positiveRealScalars) (p : D.AdelicPoints) :
    f.1.1.1 (p.1 * scalarPoint σ a.1, p.2) = (χ a : ℂ) * f.1.1.1 p := by
  have h := congrArg (fun v : D.rationalSmoothFunctions => v.1 p) (f.1.2 a)
  change (D.realTranslation (scalarPoint σ a.1) (D.rationalToSmooth f.1.1)).val p = _ at h
  rwa [CentralSimpleUnitaryData.realTranslation_apply_coe] at h

variable {U : SmallCMLevel D}

local notation "Kf" => (inverseOpposite U.obj).subgroup
local notation "Level" => CMHarrisSmoothLevel D C χ Kf
local notation "Γ(" t "," g ")" => cmHarrisComponentLattice D C U t g
local notation "Qf(" t "," g ")" => harrisUnitarySmoothQuotient n I d (Γ(t,g))
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
private local instance : Fintype I := Fintype.ofFinite I

private theorem component_value_invariant (t : Gℝ) (g : Gf) (f : Level)
    (δ : Γ(t,g)) (x : G¹) :
    f.1.1.1 (cmHarrisRealPoint D C (t * j (δ.val * x)), g) =
      f.1.1.1 (cmHarrisRealPoint D C (t * j x), g) := by
  obtain ⟨γ, hγ⟩ := δ.property
  have hγf := ((mem_cmHarrisRationalComponentGroup D U g γ.val).mp γ.property).1
  let k : Kf := ⟨g⁻¹ * (σ).finiteAdelicDiagonal γ.val * g, hγf⟩
  have h₁ : t * j (δ.val * x) = C.rationalMap γ.val * (t * j x) := by
    rw [← hγ, _root_.map_mul, cmHarrisRealComponentMap_inclusion]
    group
  have h₂ : g * k.val = (σ).finiteAdelicDiagonal γ.val * g := by
    dsimp only [k]
    group
  rw [h₁, cmHarrisRealPoint_mul, cmHarrisRealPoint_rationalMap]
  let p : D.AdelicPoints := ((σ).diagonalPoints ℝ γ.val * cmHarrisRealPoint D C (t * j x), g)
  calc
    f.1.1.1 p = f.1.1.1 (p.1, p.2 * k.val) :=
      (cmHarrisSmoothLevel_finite D C χ f k p).symm
    _ = f.1.1.1 (D.rationalDiagonal γ.val * (cmHarrisRealPoint D C (t * j x), g)) := by
      change f.1.1.1 (_, g * k.val) = f.1.1.1 (_, (σ).finiteAdelicDiagonal γ.val * g)
      rw [h₂]
      rfl
    _ = _ := cmHarrisSmoothLevel_rational D C χ f γ.val _

private theorem component_value_contDiffAt (t : Gℝ) (g : Gf) (f : Level) (x : G¹) :
    ContDiffAt ℝ ∞ (fun Y : HarrisUnitaryLieModel n I d =>
      f.1.1.1 (cmHarrisRealPoint D C (t * j (harrisUnitaryExp n I d Y * x)), g)) 0 := by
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
    D.smoothFunctions_isSmoothIn (D.rationalToSmooth f.1.1) g (point 0)
  change coord 0 ∈ Ω at h₀
  have hOpen := hΩ.mem_nhds h₀
  refine ((hF₀.contDiffAt hOpen).comp 0 hcoord.contDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hcoord.continuous.continuousAt.preimage_mem_nhds hOpen] with Y hY
  exact hf (point Y) hY

variable (S : CMHarrisCompactComponents D C U)

local notation "Q(" i ")" => Qf(S.archimedean i,S.finiteAdelic i)
local notation "Δ(" i ")" => Γ(S.archimedean i,S.finiteAdelic i)

/-- Restriction in the actual archimedean frames to the smooth left quotients. -/
def cmHarrisSmoothComponentRestriction :
    Level →ₗ[ℂ] (∀ i : S.index, Q(i)) where
  toFun f i := ⟨descend (Δ(i))
    (fun x => f.1.1.1 (cmHarrisRealPoint D C (S.archimedean i * j x), S.finiteAdelic i))
    (component_value_invariant D C χ (S.archimedean i) (S.finiteAdelic i) f),
    component_value_contDiffAt D C χ (S.archimedean i) (S.finiteAdelic i) f⟩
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

@[simp]
theorem cmHarrisSmoothComponentRestriction_apply (f : Level) (i : S.index) (x : G¹) :
    (cmHarrisSmoothComponentRestriction D C χ S f i).val (leftQuotientMap (Δ(i)) x) =
      f.1.1.1 (cmHarrisRealPoint D C (S.archimedean i * j x), S.finiteAdelic i) :=
  rfl

local notation "Kc" => harrisUnitaryCompact n I d
local notation "κ" => (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom.comp
  (harrisUnitaryCompactInclusion n I d)

theorem cmHarrisSmoothComponentRestriction_compact (k : Kc) (f : Level) (i : S.index) :
    cmHarrisSmoothComponentRestriction D C χ S
        (cmHarrisSmoothLevelKAction D C χ Kf (κ k) f) i =
      harrisUnitarySmoothCompactAction n I d (Δ(i)) k
        (cmHarrisSmoothComponentRestriction D C χ S f i) := by
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun x => ?_
  change f.1.1.1 (cmHarrisRealPoint D C (S.archimedean i * j x) *
    (κ k).1, S.finiteAdelic i * 1) =
    f.1.1.1 (cmHarrisRealPoint D C (S.archimedean i * j (x * k.val)), S.finiteAdelic i)
  have hk : (κ k).1 = cmHarrisRealPoint D C (j k.val) := rfl
  rw [mul_one (S.finiteAdelic i), hk, ← cmHarrisRealPoint_mul, mul_assoc, ← (j).map_mul]

local notation "inc" => (D.complexLieChartEquiv C).symm.toLieHom.comp
  (harrisUnitaryLieInclusion n I)
local notation "π" => cmHarrisSmoothLevelLieAction D C χ Kf
local notation "πq(" i ")" => harrisUnitarySmoothDifferential (Δ(i))
local notation "res" => cmHarrisSmoothComponentRestriction D C χ S

private theorem component_restriction_lie_real (Y : HarrisUnitaryLieModel n I d)
    (f : Level) (i : S.index) :
    res (π (inc (HarrisUnitaryLieAlgebra.mk (Y : M))) f) i =
      πq(i) (HarrisUnitaryLieAlgebra.mk (Y : M)) (res f i) := by
  let t := S.archimedean i
  let g := S.finiteAdelic i
  have hLie (X : D.realLieAlgebra) (x : (σ).Points ℝ) :
      (π ((1 : ℂ) ⊗ₜ[ℝ] X) f).1.1.1 (x, g) =
        D.rightDerivative C X (fun y => f.1.1.1 (y, g)) x := by
    change (D.smoothLie C ((1 : ℂ) ⊗ₜ[ℝ] X) (D.rationalToSmooth f.1.1)).val (x, g) = _
    rw [D.smoothLie_tmul C, one_smul]
    rfl
  obtain ⟨X, hX, hExp⟩ := cmHarris_pointsExp_normOne D C Y
  rw [harrisUnitarySmoothDifferential_real]
  apply Subtype.ext
  funext q
  refine Quotient.inductionOn' q fun u => ?_
  change (res (π (inc (HarrisUnitaryLieAlgebra.mk (Y : M))) f) i).val
    (leftQuotientMap (Δ(i)) u) = _
  rw [cmHarrisSmoothComponentRestriction_apply, LieHom.comp_apply, LieEquiv.coe_toLieHom,
    hX, hLie, harrisUnitaryRealRightAction_apply]
  unfold CentralSimpleUnitaryData.rightDerivative harrisUnitaryRealRightDerivative
  congr 1
  funext s
  change f.1.1.1 (cmHarrisRealPoint D C (t * j u) * D.pointsExp C (s • X), g) =
    (res f i).val (leftQuotientMap (Δ(i)) (u * harrisUnitaryExp n I d (s • Y)))
  rw [cmHarrisSmoothComponentRestriction_apply, _root_.map_mul, ← mul_assoc, ← hExp,
    cmHarrisRealPoint_mul D C (t * j u), cmHarrisRealPoint_chart]

theorem cmHarrisSmoothComponentRestriction_lie (X : HarrisUnitaryLieAlgebra n I)
    (f : Level) (i : S.index) :
    res (π (inc X) f) i = πq(i) X (res f i) := by
  obtain ⟨Y, Z, rfl⟩ : ∃ Y Z : HarrisUnitaryLieModel n I d,
      X = HarrisUnitaryLieAlgebra.mk (Y : M) +
        (-Complex.I) • HarrisUnitaryLieAlgebra.mk (Z : M) :=
    exists_harrisUnitaryRealDirections X
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply,
    Pi.smul_apply, component_restriction_lie_real D C χ S]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
