import Langlands.Global.AdelicL2BoundedInfinitesimalIntertwiningStatement
import Langlands.Global.AdelicCanonicalL2Smoothing
import Langlands.Global.AdelicL2FiniteVectorDerivativeDensityProof
import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Representation.Archimedean.OneParameterParametrix
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Integrating the weak Lie intertwining relation -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

namespace Langlands.Global

open Langlands.Analysis (IsIrreducibleSubrepresentation)
open Langlands.Archimedean Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- Extend the pairing identity by derivative-topology density at fixed level
and differentiate the pairing along the one-parameter subgroup. -/
theorem adelicL2BoundedInfinitesimalIntertwining :
    AdelicL2BoundedInfinitesimalIntertwiningStatement := by
  classical
  intro F _ _ G _ _ hG d hsmooth K hK
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let E := Lp ℂ 2 (canonicalMeasure F G)
  let R := canonicalL2BoundedRightAction hG
  let π := R.comp (ofInfinite F G).toMonoidHom
  let A := smoothModel F d
  let I := 𝓘(ℝ, A)
  let D := DerivativeSmoothVectors I π
  let S := Langlands.Archimedean.smoothVectors I π
  let value := DerivativeSmoothVectors.derivativeCLM I π []
  let differential (X : A) := DerivativeSmoothVectors.derivativeCLM I π [X]
  have hDifferential (X : A) (z : D) :
      differential X z = lieDerivative I π X (value z) := by
    exact iteratedLieDerivative_cons I π X [] (value z)
  dsimp only
  intro V W hV hW T hT hLie curve hCurve hCurveMul
  let finite (U : Submodule ℂ E) : Set E :=
    {x | x ∈ U ∧ IsCanonicalL2FiniteVector hG K x}
  let finiteSmooth (U : Submodule ℂ E) : Set D :=
    {z | value z ∈ finite U}
  let pairing (X : A) (z w : D) :=
    Inner.inner ℂ (T (differential X z)) (value w) +
      Inner.inner ℂ (T (value z)) (differential X w)
  have hPair (X : A) {z w : D} (hz : z ∈ closure (finiteSmooth V))
      (hw : w ∈ closure (finiteSmooth W)) : pairing X z w = 0 := by
    have hClosedSource (y : D) : IsClosed {x | pairing X x y = 0} :=
      isClosed_eq
        (((T.continuous.comp (differential X).continuous).inner continuous_const).add
          ((T.continuous.comp value.continuous).inner continuous_const)) continuous_const
    have hClosedTarget (x : D) : IsClosed {y | pairing X x y = 0} :=
      isClosed_eq
        ((continuous_const.inner value.continuous).add
          (continuous_const.inner (differential X).continuous)) continuous_const
    refine closure_minimal (t := {x | pairing X x w = 0}) ?_ (hClosedSource w) hz
    rintro x ⟨hx, hxf⟩
    refine closure_minimal (t := {y | pairing X x y = 0}) ?_ (hClosedTarget x) hw
    rintro y ⟨hy, hyf⟩
    change pairing X x y = 0
    simpa only [pairing, hDifferential] using hLie X (value x) hx hxf (value y) hy hyf
  have hUnitary (g : InfiniteAdelicGroupPoints F G) (x y : E) :
      Inner.inner ℂ (π g x) (π g y) = Inner.inner ℂ x y :=
    inner_canonicalL2RightAction hG (ofInfinite F G g) x y
  have hNormClosure (U : Submodule ℂ E)
      (hU : IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) U) :
      (U : Set E) ⊆ closure (finite U) :=
    subset_closure_canonicalL2FiniteVectors hG hK.1 hU.1 hU.2.2.1
  have hSmooth (U : Submodule ℂ E)
      (hU : IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) U)
      (x : E) (hx : x ∈ finite U) :
      Langlands.Archimedean.IsSmoothVector I π x :=
    adelicL2FiniteVectorSmoothness F G hG d hsmooth K hK U hU x hx.1 hx.2
  have hTranslate (U : Submodule ℂ E)
      (hU : IsIrreducibleSubrepresentation
        (canonicalL2RightAction F G centralSplitTorusCharacter hG) U)
      {x : E} (hx : x ∈ finite U) (g : InfiniteAdelicGroupPoints F G) :
      ∃ z ∈ closure (finiteSmooth U), value z = π g x := by
    let z : D := (DerivativeSmoothVectors.toSmooth I π).symm
      (⟨π g x, Langlands.Archimedean.isSmoothVector_apply I π (hSmooth U hU x hx) g⟩ : S)
    have hz : value z = π g x := by
      change (DerivativeSmoothVectors.toSmooth I π z : E) = _
      simp only [z, LinearEquiv.apply_symm_apply]
    obtain ⟨L, hL, hFixed⟩ := hx.2.2
    have hzU : value z ∈ U := hz ▸ hU.2.2.1 (ofInfinite F G g) x hx.1
    have hzL (l : FiniteAdelicGroupPoints F G) (hl : l ∈ L) :
        R (ofFinite F G l) (value z) = value z := by
      rw [hz]
      change R (ofFinite F G l) (R (ofInfinite F G g) x) = R (ofInfinite F G g) x
      rw [← mul_apply_eq_comp, ← map_mul, (factors_commute F G g l).eq.symm, map_mul,
        mul_apply_eq_comp]
      exact congrArg (R (ofInfinite F G g)) (hFixed l hl)
    refine ⟨z, closure_mono ?_ (adelicL2FiniteVectorDerivativeDensity
      F G hG K hK.1 d hsmooth U hU.1 hU.2.2.1 L hL z hzU hzL), hz⟩
    intro u hu
    exact ⟨hu.1, hu.2.1⟩
  have hCurveZero : curve 0 = 1 := by
    have h := hCurveMul 0 0
    rw [add_zero] at h
    exact left_eq_mul.mp h
  let X : A := mfderiv 𝓘(ℝ, ℝ) I curve 0 (1 : ℝ)
  let : NormedSpace ℝ E := NormedSpace.complexToReal
  let : Module ℝ E := (NormedSpace.complexToReal : NormedSpace ℝ E).toModule
  have hOrbitDerivative
      (x : E) (t : ℝ) (hx : Langlands.Archimedean.IsSmoothVector I π (π (curve t) x)) :
      HasDerivAt (fun s => π (curve s) x) (lieDerivative I π X (π (curve t) x)) t := by
    have atZero : HasDerivAt (fun s => π (curve s) (π (curve t) x))
        (lieDerivative I π X (π (curve t) x)) (t - t) := by
      simpa only [X, sub_self, hCurveZero, map_one, one_apply_eq_self] using
        OneParameterParametrix.hasDerivAt_orbit_oneParameter π hCurve hCurveMul hx 0
    have shift : (fun s => π (curve (s - t)) (π (curve t) x)) = fun s => π (curve s) x := by
      funext s
      rw [← mul_apply_eq_comp, ← map_mul, ← hCurveMul, sub_add_cancel]
    simpa only [shift] using atZero.comp_sub_const t t
  have hPairing (x y : E) (hx : x ∈ finite V) (hy : y ∈ finite W) (t : ℝ) :
      Inner.inner ℂ (T (π (curve t) x)) (π (curve t) y) = Inner.inner ℂ (T x) y := by
    let f (s : ℝ) := Inner.inner ℂ (T (π (curve s) x)) (π (curve s) y)
    have hDerivative (s : ℝ) : HasDerivAt f 0 s := by
      obtain ⟨z, hz, hzValue⟩ := hTranslate V hV hx (curve s)
      obtain ⟨w, hw, hwValue⟩ := hTranslate W hW hy (curve s)
      have hWeak := hPair X hz hw
      change pairing X z w = 0 at hWeak
      simp only [pairing, hDifferential, hzValue, hwValue] at hWeak
      have hx' := hOrbitDerivative x s
        (Langlands.Archimedean.isSmoothVector_apply I π (hSmooth V hV x hx) (curve s))
      have hy' := hOrbitDerivative y s
        (Langlands.Archimedean.isSmoothVector_apply I π (hSmooth W hW y hy) (curve s))
      have hTx : HasDerivAt (fun u => T (π (curve u) x))
          (T (lieDerivative I π X (π (curve s) x))) s :=
        (T.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s hx'
      have hd := ((isBoundedBilinearMap_inner (𝕜 := ℂ) (E := E)).hasFDerivAt
        (T (π (curve s) x), π (curve s) y)).comp_hasDerivAt s (hTx.prodMk hy')
      change HasDerivAt f (fderivInnerCLM ℂ (T (π (curve s) x), π (curve s) y)
        (T (lieDerivative I π X (π (curve s) x)), lieDerivative I π X (π (curve s) y))) s at hd
      rw [fderivInnerCLM_apply, add_comm, hWeak] at hd
      exact hd
    have h := is_const_of_deriv_eq_zero
      (fun s => (hDerivative s).differentiableAt) (fun s => (hDerivative s).deriv) t 0
    simpa only [f, hCurveZero, map_one, one_apply_eq_self] using h
  intro t x hx
  refine closure_minimal (t := {v | T (π (curve t) v) = π (curve t) (T v)}) ?_
    (isClosed_eq (T.continuous.comp (π (curve t)).continuous)
      ((π (curve t)).continuous.comp T.continuous)) (hNormClosure V hV hx)
  intro v hv
  let z := T (π (curve t) v) - π (curve t) (T v)
  have hz : z ∈ W := W.sub_mem
    (hT _ (hV.2.2.1 (ofInfinite F G (curve t)) v hv.1))
    (hW.2.2.1 (ofInfinite F G (curve t)) _ (hT v hv.1))
  have hOrthogonal (y : E) (hy : y ∈ W) : Inner.inner ℂ z (π (curve t) y) = 0 := by
    refine closure_minimal (t := {w | Inner.inner ℂ z (π (curve t) w) = 0}) ?_
      (isClosed_eq (continuous_const.inner (π (curve t)).continuous) continuous_const)
      (hNormClosure W hW hy)
    intro w hw
    change Inner.inner ℂ (T (π (curve t) v) - π (curve t) (T v)) (π (curve t) w) = 0
    rw [inner_sub_left, hPairing v w hv hw, hUnitary, sub_self]
  have h := hOrthogonal (π (curve t)⁻¹ z) (hW.2.2.1 (ofInfinite F G (curve t)⁻¹) z hz)
  rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h)

end Langlands.Global
