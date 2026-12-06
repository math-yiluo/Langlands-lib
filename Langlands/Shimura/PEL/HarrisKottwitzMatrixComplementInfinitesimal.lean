import Langlands.Shimura.PEL.HarrisDiscreteSeriesFinitenessReduction
import Langlands.Shimura.PEL.HarrisKottwitzMatrixPlaceTests
import Langlands.Shimura.PEL.HarrisKottwitzMatrixProduct
import Langlands.Shimura.Unitary.DefinitePositivity

/-! # Infinitesimal characters of compact-complement subrepresentations -/

noncomputable section

open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.Kostant
open scoped Matrix

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 60000

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u a h

variable (n : ℕ) {I : Type u} [DecidableEq I] (d : I)

local notation "L" => HarrisUnitaryLieAlgebra n I
local notation "J" => harrisMatrixCompactComplement n d
local notation "A" => Matrix (Fin n) (Fin n) ℂ

private theorem exp_mem_complement {Y : L} (hY : Y ∈ harrisUnitaryRealForm n I d)
    (hd : Y.matrices d = 0) (t : ℝ) : harrisUnitaryExpCurve Y hY t ∈ J := by
  apply MonoidHom.mem_ker.mpr
  apply Subtype.ext
  apply Units.ext
  funext u
  change NormedSpace.exp (t • Y.matrices d) = 1
  rw [hd, smul_zero, NormedSpace.exp_zero]

private theorem realForm_single {i : I} (hi : i ≠ d) {Z : A} (hZ : Z + star Z = 0) :
    matrixFactorLieInclusion (fun _ : I => n) i Z ∈ harrisUnitaryRealForm n I d := by
  change Pi.single i Z + harrisArchimedeanInvolution n I d (Pi.single i Z) = 0
  funext j
  change (Pi.single i Z : I → A) j +
    signatureAdjoint n (if j = d then n - 1 else n) ((Pi.single i Z : I → A) j) = 0
  by_cases hj : j = i
  · subst j
    simpa only [Pi.single_eq_same, ite_eq_right hi, signatureAdjoint_self_apply] using hZ
  · simp [Pi.single_eq_of_ne hj]

variable (R : HarrisMatrixRealRepresentation.{u,h} n I d) (F : Submodule ℂ R.Space)
  [FiniteDimensional ℂ F]
  (hF : ∀ (c : harrisMatrixCompactComplement n d) (v : R.Space), v ∈ F → R.action c.val v ∈ F)
  (hK : F ≤ (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule)

local notation "Vfin" =>
  (FiniteVectors.subrepresentation (harrisMatrixCompactAction n I d R.action)).toSubmodule
local notation "jF" => (Submodule.inclusion hK : F →ₗ[ℂ] Vfin)

include hF in
private theorem realForm_lie_mem {Y : L} (hY : Y ∈ harrisUnitaryRealForm n I d)
    (hd : Y.matrices d = 0) (v : F) :
    (R.lie Y (jF v) : R.Space) ∈ F := by
  let f : ℝ → R.Space := fun t => R.action (harrisUnitaryExpCurve Y hY t) v.val
  have hf (t : ℝ) : f t ∈ F :=
    hF ⟨harrisUnitaryExpCurve Y hY t, exp_mem_complement n d hY hd t⟩ v.val v.property
  have hder : HasDerivAt f (R.lie Y (jF v) : R.Space) 0 := R.differentiates Y hY (jF v)
  apply (Submodule.closed_of_finiteDimensional F).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp hder)
  exact Filter.Eventually.of_forall fun t => by
    rw [slope_def_module]
    exact F.smul_mem _ (F.sub_mem (hf t) (hf 0))

include hF in
private theorem lie_mem_single {i : I} (hi : i ≠ d) (Z : A) (v : F) :
    (R.lie (matrixFactorLieInclusion (fun _ : I => n) i Z) (jF v) : R.Space) ∈ F := by
  let φ := R.lie.comp (matrixFactorLieInclusion (fun _ : I => n) i)
  have hskew (Y : A) (hY : Y + star Y = 0) : (φ Y (jF v) : R.Space) ∈ F := by
    apply realForm_lie_mem n d R F hF hK (realForm_single n d hi hY) _ v
    change (Pi.single i Y : I → A) d = 0
    rw [Pi.single_eq_of_ne hi.symm]
  let X := Z - star Z
  let Y := Complex.I • (Z + star Z)
  have hX : X + star X = 0 := by
    simp only [X, star_sub, star_star]
    abel
  have hY : Y + star Y = 0 := by
    simp only [Y, star_smul, star_add, star_star, show star Complex.I = -Complex.I from Complex.conj_I]
    module
  have hi2 : (-Complex.I / 2) * Complex.I = (1 / 2 : ℂ) := by
    rw [div_mul_eq_mul_div, neg_mul, Complex.I_mul_I, neg_neg]
  have hsplit : Z = (1 / 2 : ℂ) • X + (-Complex.I / 2) • Y := by
    simp only [X, Y, smul_smul, hi2, smul_sub, smul_add]
    module
  change (φ Z (jF v) : R.Space) ∈ F
  rw [hsplit]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    Submodule.coe_add, Submodule.coe_smul]
  exact F.add_mem (F.smul_mem _ (hskew X hX)) (F.smul_mem _ (hskew Y hY))

variable (i : I) (hi : i ≠ d)

local notation "ξR" => R.lie.comp (harrisMatrixPlaceLie n I i)

/-- The compact-place Lie action on a finite-dimensional complement invariant
subspace of the full compact-finite space, in the reversed matrix coordinates. -/
def harrisMatrixCompactPlaceLieAction : A →ₗ⁅ℂ⁆ Module.End ℂ F where
  toFun Z :=
    { toFun := fun v => ⟨ξR Z (jF v),
        lie_mem_single n d R F hF hK hi ((Matrix.reindexAlgEquiv ℂ ℂ (Fin.revPerm (n := n))) Z) v⟩
      map_add' := fun x y => Subtype.ext
        (congrArg (fun w : Vfin => (w : R.Space)) (map_add ((ξR) Z) (jF x) (jF y)))
      map_smul' := fun c x => Subtype.ext
        (congrArg (fun w : Vfin => (w : R.Space)) (map_smul ((ξR) Z) c (jF x))) }
  map_add' X Y := LinearMap.ext fun v =>
    Subtype.ext (congrArg (fun w : Vfin => (w : R.Space))
      (LinearMap.congr_fun (map_add (ξR) X Y) (jF v)))
  map_smul' c X := LinearMap.ext fun v =>
    Subtype.ext (congrArg (fun w : Vfin => (w : R.Space))
      (LinearMap.congr_fun (map_smul (ξR) c X) (jF v)))
  map_lie' {X Y} := LinearMap.ext fun v =>
    Subtype.ext (congrArg (fun w : Vfin => (w : R.Space))
      (LinearMap.congr_fun ((ξR).map_lie X Y) (jF v)))

variable {V₀ : Type a} [AddCommGroup V₀] [Module ℂ V₀]
  (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V₀)

/-- The compact-place Lie action on a finite-dimensional complement
subrepresentation inherits the prescribed infinitesimal character at that place. -/
def HarrisMatrixComplementInfinitesimalStatement : Prop :=
  HasCommonInfinitesimalCharacter ξ R.lie →
    HasCommonInfinitesimalCharacter (ξ.comp (harrisMatrixPlaceLie n I i))
      (harrisMatrixCompactPlaceLieAction n d R F hF hK i hi)

theorem harrisMatrixComplementInfinitesimal_statement :
    HarrisMatrixComplementInfinitesimalStatement n d R F hF hK i hi ξ := by
  intro hξ z
  obtain ⟨c, hc, hcR⟩ := hasCommonInfinitesimalCharacter_harrisMatrixPlace n I hξ i z
  refine ⟨c, hc, LinearMap.ext fun v => ?_⟩
  have h := lift_intertwines (harrisMatrixCompactPlaceLieAction n d R F hF hK i hi)
    (ξR) (jF) (fun _ _ => rfl) z.val v
  have hs := LinearMap.congr_fun hcR (jF v)
  apply Submodule.inclusion_injective hK
  exact h.trans hs

end Langlands.Shimura.KottwitzReal
