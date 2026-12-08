import Langlands.Global.ArchimedeanPlaceModel
import Langlands.Automorphic.CuspidalL2.Representation
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Global.RepresentationHeightDominationProof

/-! # The single-place function block of an adelic realization -/

noncomputable section

universe u

open NumberField Set Topology
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.Global.ArchimedeanPlaceModel

open Langlands.Automorphic Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open ArchimedeanGL ContinuousRationalFunctions RankinSelbergGlobal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
  (P : ArchimedeanPlaceModel F 𝕜)

local notation "G" => Langlands.GeneralLinear n 𝕜
local notation "M" => Matrix (Fin n) (Fin n) 𝕜
local notation "I" => InfiniteAdelicGL F n
local notation "AM" => ArchimedeanMatrix F n
local notation "e" => archimedeanGLCoordinates F n

/-- Insertion into the infinite adelic group, before adjoining the finite identity. -/
private def infiniteInclusion : G →* I :=
  (e).symm.toMonoidHom.comp (P.mixedInclusion n)

private theorem infinite_inclusion (y : G) :
    AdelicGL.infinite F n (P.inclusion n y) = P.infiniteInclusion y :=
  AdelicGL.infinite_ofInfinite F n _

/-- The function obtained by evaluating a realized vector on a single-place slice. -/
def realizationSlice (S : OperatorRealization F n) (v : S.Space) (a : AdelicGL F n) :
    G → ℂ :=
  fun y => ContinuousRationalFunctions.evaluate F n (S.toContinuous v) (P.inclusion n y * a)

private theorem slice_eq_infinite (S : OperatorRealization F n) (v : S.Space)
    (a : AdelicGL F n) (y : G) :
    P.realizationSlice S v a y =
      (finiteSmoothSlice F n (AdelicGL.finite F n a) (S.ambient v)).val
        (P.infiniteInclusion y * AdelicGL.infinite F n a) := by
  rw [realizationSlice, S.evaluate_toContinuous, finiteSmoothSlice_apply]
  congr 1
  apply AdelicGL.ext_infinite_finite F n
  · rw [map_mul, P.infinite_inclusion, AdelicGL.infinite_pair]
  · rw [map_mul, P.finite_inclusion, one_mul, AdelicGL.finite_pair]

private def restrict (f : SmoothFunctions F n) : G → ℂ :=
  fun y => f.val (P.infiniteInclusion y)

private theorem smooth_restrict (f : SmoothFunctions F n) :
    ContMDiff (matrixModel 𝕜 n) 𝓘(ℝ, ℂ) ∞ (P.restrict f) :=
  f.property.comp (P.contMDiff_mixedInclusion (n := n))

private theorem slice_eq_restrict (S : OperatorRealization F n) (v : S.Space)
    (a : AdelicGL F n) :
    P.realizationSlice S v a = P.restrict (smoothRightAction F n (AdelicGL.infinite F n a)
      (finiteSmoothSlice F n (AdelicGL.finite F n a) (S.ambient v))) :=
  funext (P.slice_eq_infinite S v a)

private def lieInclusion (X : M) : RealLieAlgebra F n :=
  match P with
  | .ofIsReal hw => realPlaceLieInclusion F n ⟨_, hw⟩ X
  | .ofIsComplex hw => complexPlaceLieInclusion F n ⟨_, hw⟩ X

private theorem derivative_eq_extension {f : G → ℂ}
    (hf : ContMDiff (matrixModel 𝕜 n) 𝓘(ℝ, ℂ) ∞ f) (E : M → ℂ)
    (hE : ∀ y : G, E y.val = f y) (X : M) (y : G) :
    rightDerivative (matrixModel 𝕜 n) X f y = fderiv ℝ E y.val (y.val * X) := by
  rw [rightDerivative_eq_fderiv hf]
  have he : unitsExtension f =ᶠ[𝓝 y.val] E := by
    filter_upwards [Units.isOpenEmbedding_val.isOpen_range.mem_nhds
      (show y.val ∈ Set.range (Units.val : G → M) from ⟨y, rfl⟩)] with z hz
    obtain ⟨g, rfl⟩ := hz
    rw [unitsExtension_val, hE]
  rw [he.fderiv_eq]

private theorem rightDerivative_restrict (f : SmoothFunctions F n) (X : M) :
    rightDerivative (matrixModel 𝕜 n) X (P.restrict f) =
      P.restrict (smoothDifferential F n (P.lieInclusion X) f) := by
  funext y
  cases P with
  | ofIsReal hw =>
    let w : {v : InfinitePlace F // v.IsReal} := ⟨_, hw⟩
    rw [derivative_eq_extension ((ofIsReal hw).smooth_restrict f)
      (coordinateExtension F n f ∘ realPlaceMatrix w) ?_]
    · exact fderiv_realPlaceRestriction w f y X
    · intro g
      change coordinateExtension F n f (realPlaceMatrix w g.val) =
        f.val ((e).symm (realPlaceGL F n w g))
      rw [← realPlaceGL_val w g, coordinateExtension_apply]
  | ofIsComplex hw =>
    let w : {v : InfinitePlace F // v.IsComplex} := ⟨_, hw⟩
    rw [derivative_eq_extension ((ofIsComplex hw).smooth_restrict f)
      (coordinateExtension F n f ∘ complexPlaceMatrix w) ?_]
    · exact fderiv_complexPlaceRestriction w f y X
    · intro g
      change coordinateExtension F n f (complexPlaceMatrix w g.val) =
        f.val ((e).symm (complexPlaceGL F n w g))
      rw [← complexPlaceGL_val w g, coordinateExtension_apply]

private def conjugateDirection (a : I) (Y : RealLieAlgebra F n) : RealLieAlgebra F n :=
  (realLieAlgebraToMatrix F n).symm ((e a).inv * realLieAlgebraToMatrix F n Y * (e a).val)

private theorem differential_rightAction (a : I) (f : SmoothFunctions F n)
    (Y : RealLieAlgebra F n) :
    smoothDifferential F n Y (smoothRightAction F n a f) =
      smoothRightAction F n a (smoothDifferential F n (conjugateDirection a Y) f) := by
  let R : AM →L[ℝ] AM := ContinuousLinearMap.mulLeftRight ℝ AM 1 (e a).val
  have hR (X : AM) : R X = X * (e a).val := by
    simp [R, ContinuousLinearMap.mulLeftRight_apply]
  apply Subtype.ext
  funext g
  have hE (b : ArchimedeanGL F n) :
      (coordinateExtension F n f ∘ R) b.val =
        (smoothRightAction F n a f).val ((e).symm b) := by
    rw [Function.comp_apply, hR, ← Units.val_mul, coordinateExtension_apply,
      smoothRightAction_apply, map_mul, ContinuousMulEquiv.symm_apply_apply]
  rw [smoothDifferential_eq_of_extension F n Y _ _ hE, smoothRightAction_apply,
    smoothDifferential_apply]
  have harg : R (e g).val = (e (g * a)).val := by rw [hR, map_mul]; rfl
  have hd : DifferentiableAt ℝ (coordinateExtension F n f) (R (e g).val) := by
    rw [harg]
    exact (coordinateExtension_contDiffAt F n f (e (g * a))).differentiableAt (by simp)
  rw [fderiv_comp _ hd R.differentiableAt, R.fderiv, ContinuousLinearMap.comp_apply, harg]
  congr 1
  rw [hR, conjugateDirection, LinearEquiv.apply_symm_apply, map_mul, Units.val_mul]
  rw [← mul_assoc, ← mul_assoc, mul_assoc (e g).val (e a).val (e a).inv,
    (e a).val_inv, mul_one]

set_option maxHeartbeats 800000 in
private theorem rightDerivative_slice (S : OperatorRealization F n) (v : S.Space)
    (a : AdelicGL F n) (X : M) :
    rightDerivative (matrixModel 𝕜 n) X (P.realizationSlice S v a) =
      P.realizationSlice S
        (S.envelopingAction (envelopingGenerator F n
          (complexify F n (conjugateDirection (AdelicGL.infinite F n a) (P.lieInclusion X)))) v) a := by
  let Y := conjugateDirection (AdelicGL.infinite F n a) (P.lieInclusion X)
  let D := envelopingGenerator F n (complexify F n Y)
  change _ = P.realizationSlice S (S.envelopingAction D v) a
  have hs : finiteSmoothSlice F n (AdelicGL.finite F n a) (S.ambient (S.envelopingAction D v)) =
      smoothDifferential F n Y (finiteSmoothSlice F n (AdelicGL.finite F n a) (S.ambient v)) := by
    rw [S.ambient_envelopingAction, finiteSmoothSlice_envelopingAction]
    simp only [D, envelopingAction_real_generator]
  rw [P.slice_eq_restrict S v a, P.rightDerivative_restrict, differential_rightAction,
    P.slice_eq_restrict S (S.envelopingAction D v) a, hs]

private theorem norm_one_entry_le {𝕝 : Type} [RCLike 𝕝] (i j : Fin n) :
    ‖(1 : Matrix (Fin n) (Fin n) 𝕝) i j‖ ≤ (1 : ℝ) := by
  rw [Matrix.one_apply]
  split_ifs <;> simp

private theorem norm_mixed_entry_le (y : G) (i j : Fin n) :
    ‖(P.mixedInclusion n y).val i j‖ ≤ unitHeight y := by
  have hh : 1 ≤ unitHeight y := one_le_unitHeight y
  have hz : 0 ≤ unitHeight y := zero_le_one.trans hh
  have he : ‖y.val i j‖ ≤ unitHeight y :=
    (RepresentationGrowth.norm_entry_le_linfty_opNorm y.val i j).trans
      (norm_val_le_unitHeight y)
  cases P with
  | ofIsReal hw =>
    let w : {v : InfinitePlace F // v.IsReal} := ⟨_, hw⟩
    apply norm_prod_le_iff.2
    constructor
    · apply (pi_norm_le_iff_of_nonneg hz).2
      intro v
      change ‖((Pi.mulSingle w y : {v : InfinitePlace F // v.IsReal} →
        Langlands.GeneralLinear n ℝ) v).val i j‖ ≤ _
      by_cases hv : v = w
      · subst v
        rw [Pi.mulSingle_eq_same]
        exact he
      · rw [Pi.mulSingle_eq_of_ne hv, Units.val_one]
        exact (norm_one_entry_le i j).trans hh
    · apply (pi_norm_le_iff_of_nonneg hz).2
      intro v
      exact (norm_one_entry_le (𝕝 := ℂ) i j).trans hh
  | ofIsComplex hw =>
    let w : {v : InfinitePlace F // v.IsComplex} := ⟨_, hw⟩
    apply norm_prod_le_iff.2
    constructor
    · apply (pi_norm_le_iff_of_nonneg hz).2
      intro v
      exact (norm_one_entry_le (𝕝 := ℝ) i j).trans hh
    · apply (pi_norm_le_iff_of_nonneg hz).2
      intro v
      change ‖((Pi.mulSingle w y : {v : InfinitePlace F // v.IsComplex} →
        Langlands.GeneralLinear n ℂ) v).val i j‖ ≤ _
      by_cases hv : v = w
      · subst v
        rw [Pi.mulSingle_eq_same]
        exact he
      · rw [Pi.mulSingle_eq_of_ne hv, Units.val_one]
        exact (norm_one_entry_le i j).trans hh

private theorem height_infiniteInclusion (y : G) :
    matrixHeight F n (P.infiniteInclusion y) ≤ (1 + (n : ℝ) ^ 2) * unitHeight y := by
  have hval (x : G) : ‖(P.mixedInclusion n x).val‖ ≤ (n : ℝ) ^ 2 * unitHeight x := by
    calc
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, ‖(P.mixedInclusion n x).val i j‖ :=
        RepresentationGrowth.linfty_opNorm_le_sum _
      _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, unitHeight x :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => P.norm_mixed_entry_le x i j
      _ = _ := by simp [nsmul_eq_mul, pow_two, mul_assoc]
  have hi := hval y⁻¹
  rw [map_inv, unitHeight_inv] at hi
  have hc : (n : ℝ) ^ 2 * unitHeight y ≤ (1 + (n : ℝ) ^ 2) * unitHeight y :=
    mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (one_le_unitHeight y))
  have h1 : 1 ≤ (1 + (n : ℝ) ^ 2) * unitHeight y :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (sq_nonneg _)) (one_le_unitHeight y)
  unfold matrixHeight
  have hcoord (x : G) : e (P.infiniteInclusion x) = P.mixedInclusion n x :=
    (e).apply_symm_apply _
  rw [hcoord]
  exact max_le h1 (max_le ((hval y).trans hc) (hi.trans hc))

private def moderateFunctions : Submodule ℂ (G → ℂ) where
  carrier := {f | ∃ (C : ℝ), 0 ≤ C ∧ ∃ k : ℕ, ∀ y : G, ‖f y‖ ≤ C * unitHeight y ^ k}
  zero_mem' := ⟨0, le_rfl, 0, by simp⟩
  add_mem' := by
    rintro f h ⟨C, hC, k, hk⟩ ⟨D, hD, l, hl⟩
    refine ⟨C + D, add_nonneg hC hD, max k l, fun y => ?_⟩
    rw [add_mul]
    have hH := one_le_unitHeight y
    exact (norm_add_le (f y) (h y)).trans (add_le_add
      ((hk y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (le_max_left k l)) hC))
      ((hl y).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (le_max_right k l)) hD)))
  smul_mem' := by
    rintro c f ⟨C, hC, k, hk⟩
    refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, k, fun y => ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk y) (norm_nonneg _)

private theorem slice_moderate (S : OperatorRealization F n) (v : S.Space)
    (a : AdelicGL F n) : P.realizationSlice S v a ∈ moderateFunctions (𝕜 := 𝕜) (n := n) := by
  have hg : ArchimedeanGL.HasPolynomialGrowth F n
      (finiteSmoothSlice F n (AdelicGL.finite F n a) (S.ambient v)).val :=
    (S.isAutomorphicForm_ambient v).2.2.2 (AdelicGL.finite F n a)
  obtain ⟨C, hC, k, hk⟩ := hg.rightTranslate (AdelicGL.infinite F n a)
  refine ⟨C * (1 + (n : ℝ) ^ 2) ^ k, by positivity, k, fun y => ?_⟩
  rw [P.slice_eq_infinite]
  calc
    _ ≤ C * matrixHeight F n (P.infiniteInclusion y) ^ k := hk _
    _ ≤ C * ((1 + (n : ℝ) ^ 2) * unitHeight y) ^ k :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matrixHeight_nonneg F n _)
        (P.height_infiniteInclusion y) k) hC
    _ = _ := by rw [mul_pow, mul_assoc]

private def blockSpace (S : OperatorRealization F n) : Submodule ℂ (G → ℂ) :=
  Submodule.span ℂ {f | ∃ (v : S.Space) (a : AdelicGL F n), f = P.realizationSlice S v a}

private theorem blockSpace_smooth (S : OperatorRealization F n) :
    ∀ f ∈ P.blockSpace S, ContMDiff (matrixModel 𝕜 n) 𝓘(ℝ, ℂ) ∞ f := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, a, rfl⟩ := hf
    rw [P.slice_eq_restrict]
    exact P.smooth_restrict _
  | zero => exact contMDiff_const
  | add f g hf hg hfs hgs => exact hfs.add hgs
  | smul c f hf hfs =>
    exact ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp hfs

set_option maxHeartbeats 800000 in
private theorem blockSpace_translate (S : OperatorRealization F n) (g : G) :
    ∀ f ∈ P.blockSpace S, Whittaker.rightTranslation ℂ G g f ∈ P.blockSpace S := by
  have hle : P.blockSpace S ≤ (P.blockSpace S).comap (Whittaker.rightTranslation ℂ G g) :=
    Submodule.span_le.2 (by
      rintro h ⟨v, a, rfl⟩
      apply Submodule.subset_span
      refine ⟨v, P.inclusion n g * a, funext fun y => ?_⟩
      change P.realizationSlice S v a (y * g) = P.realizationSlice S v (P.inclusion n g * a) y
      simp only [realizationSlice, map_mul, mul_assoc])
  exact fun _ hf => hle hf

set_option maxHeartbeats 800000 in
private theorem blockSpace_derivative (S : OperatorRealization F n) (X : M) :
    ∀ f ∈ P.blockSpace S, rightDerivative (matrixModel 𝕜 n) X f ∈ P.blockSpace S := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, a, rfl⟩ := hf
    rw [P.rightDerivative_slice]
    exact Submodule.subset_span ⟨_, a, rfl⟩
  | zero =>
    have h : rightDerivative (matrixModel 𝕜 n) X (0 : G → ℂ) = 0 :=
      (rightDerivativeLinearMap (P.blockSpace S) (P.blockSpace_smooth S) X).map_zero
    rw [h]
    exact (P.blockSpace S).zero_mem
  | add f g hf hg hfd hgd =>
    rw [rightDerivative_add (P.blockSpace_smooth S f hf) (P.blockSpace_smooth S g hg) X]
    exact (P.blockSpace S).add_mem hfd hgd
  | smul c f hf hfd =>
    rw [rightDerivative_smul (P.blockSpace_smooth S f hf) c X]
    exact (P.blockSpace S).smul_mem c hfd

private theorem blockSpace_moderate (S : OperatorRealization F n) :
    P.blockSpace S ≤ moderateFunctions :=
  Submodule.span_le.2 (by
    rintro h ⟨v, a, rfl⟩
    exact P.slice_moderate S v a)

/-- The block of local functions spanned by the slices of the adelic realization. -/
def placeBlock (S : OperatorRealization F n) : Block 𝕜 n where
  space := P.blockSpace S
  smooth := P.blockSpace_smooth S
  translate := P.blockSpace_translate S
  derivative := P.blockSpace_derivative S
  moderateGrowth _ hf := by
    obtain ⟨C, _, k, hk⟩ := P.blockSpace_moderate S hf
    exact ⟨C, k, hk⟩

/-- Every evaluated vector with any adelic offset belongs to its single-place block. -/
theorem realizationSlice_mem_placeBlock (S : OperatorRealization F n) (v : S.Space)
    (a : AdelicGL F n) : P.realizationSlice S v a ∈ (P.placeBlock S).space :=
  Submodule.subset_span ⟨v, a, rfl⟩

end Langlands.Global.ArchimedeanPlaceModel
