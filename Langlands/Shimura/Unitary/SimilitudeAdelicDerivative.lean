import Langlands.Shimura.Unitary.SimilitudePlotSmooth
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair
import Langlands.Global.InfiniteAdelicGroupManifold
import Langlands.Geometry.Manifold.GroupPathDerivative
import Langlands.Automorphic.GroupSchemeManifoldSmooth

/-! # Right derivatives of the Harris similitude group as orbit derivatives

Let `D` be central simple algebra data with similitude group `GG` over `ℚ`, and assume that the
group scheme `D.rationalGroupScheme` is smooth of relative dimension `d`. The infinite adelic
points `GG(𝔸_{ℚ,∞})` then carry the Library's Lie group structure
(`InfiniteAdelicGroupPoints.smoothChartedSpace`, `InfiniteAdelicGroupPoints.smoothLieGroup`),
and `D.infiniteAdelicPointsContinuousEquiv` identifies them with `GG(ℝ)`.

For `X` in the real Lie algebra `𝔤` of `GG(ℝ)`, `CentralSimpleUnitaryData.adelicLieVector` is the
velocity at `0` of the path `t ↦ exp(tX)` in `GG(𝔸_{ℚ,∞})`, an element of the Lie algebra
`GroupLieAlgebra` of that Lie group. `CentralSimpleUnitaryData.rightDerivative_comp_symm`: for a
smooth function `f` on `GG(𝔸_{ℚ,∞})`, the right derivative `R_X` of `f` transported to `GG(ℝ)`
is the orbit derivative of `f` in the direction `adelicLieVector X`.

See `SimilitudeAdelicDerivative.md`.
-/

noncomputable section

open scoped Classical TensorProduct ContDiff Topology Manifold CategoryTheory.MonObj
open Set MvPolynomial NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ A)

/-- **Coordinate-smooth families from smooth coordinates.** A family of real similitudes,
parametrized by a real normed space, whose coordinates in the basis `b` are smooth gives a
coordinate-smooth family of points of the similitude group scheme over `𝔸_{ℚ,∞}`. -/
theorem coordinateSmooth_of_contDiff {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (y : W → σ.Points ℝ)
    (hy : ∀ v : SimilitudeVariable κ, ContDiff ℝ ∞ fun w => σ.similitudeValues b (y w) v) :
    (SchemeModel.groupScheme b σ).CoordinateSmooth (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ))
      (B := mixedEmbedding.mixedSpace ℚ) (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
      𝓘(ℝ, W) (fun w => (SchemeModel.affinePointsEquiv b σ
        (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).symm
          (σ.pointsMap RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom
            (y w))) := by
  intro a
  rw [contMDiff_iff_contDiff]
  have hpoly (P0 : MvPolynomial (SimilitudeVariable κ) ℚ) :
      ContDiff ℝ ∞ (fun w => aeval (fun v => σ.similitudeValues b (y w) v) P0) := by
    induction P0 using MvPolynomial.induction_on with
    | C q =>
      simp only [aeval_C]
      exact contDiff_const
    | add p q hp hq =>
      simp only [_root_.map_add]
      exact hp.add hq
    | mul_X p v hp =>
      simp only [_root_.map_mul, aeval_X]
      exact hp.mul (hy v)
  have hψc : Continuous (fun t : ℝ => InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
      (RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv t)) :=
    (Langlands.Automorphic.CuspidalWhittaker.continuous_ringEquiv_mixedSpace ℚ).comp
      RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.continuous
  let ψ : ℝ →L[ℝ] mixedEmbedding.mixedSpace ℚ :=
    (((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom.comp
      RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toRingHom
      ).toAddMonoidHom).toRealLinearMap hψc
  obtain ⟨P0, hP0⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (σ.similitudeCoordinateRing b))).hom a)
  have heval (w : W) :
      (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
        ((SchemeModel.groupScheme b σ).affinePointEvaluation
          (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ))
          ((SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).symm
            (σ.pointsMap
              RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom
              (y w))) a) =
        ψ (aeval (fun v => σ.similitudeValues b (y w) v) P0) := by
    refine (congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
      (SchemeModel.affinePointEvaluation_symm b σ (InfiniteAdeles ℚ) _ a)).trans ?_
    rw [← hP0]
    refine (congrArg (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
      (similitudeHom_quotient b σ (S := InfiniteAdeles ℚ) _ P0)).trans ?_
    rw [similitudeValues_pointsMap, ← comp_aeval_apply]
    rfl
  have h := ψ.contDiff.comp (hpoly P0)
  convert h using 1
  funext w
  exact heval w

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.Geometry.Manifold

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

omit [IsScalarTower E K A] in
/-- The inverse of `D.infiniteAdelicPointsContinuousEquiv` in terms of the similitude points over
`𝔸_{ℚ,∞}`. -/
theorem infiniteAdelicPointsContinuousEquiv_symm_apply (g : D.rationalInvolution.Points ℝ) :
    D.infiniteAdelicPointsContinuousEquiv.symm g =
      (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
        (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).symm
        (D.rationalInvolution.pointsMap
          RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom g) := by
  apply D.infiniteAdelicPointsContinuousEquiv.injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  exact (D.rationalInvolution.infiniteRealPoint_symm D.rationalBasis g).symm

section Exp

open scoped Matrix.Norms.Operator

/-- The coordinates of `exp(tX)` in the basis `D.rationalBasis` are smooth functions of `t`. -/
theorem contDiff_similitudeValues_pointsExp (X : D.realLieAlgebra)
    (v : SimilitudeVariable (Fin (Module.finrank ℚ A))) :
    ContDiff ℝ ∞ fun t : ℝ =>
      D.rationalInvolution.similitudeValues D.rationalBasis (D.pointsExp C (t • X)) v := by
  have hexp (Y : ℝ ⊗[ℚ] A) (L : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ) :
      ContDiff ℝ ∞ fun t : ℝ => L (D.realExp C (t • Y)) := by
    let e := D.realMatrixEquiv C
    let L' : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap (L ∘ₗ e.symm.toLinearEquiv.toLinearMap)
    have hE : ContDiff ℝ ∞
        (NormedSpace.exp : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) →
          ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)) :=
      contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt
    have h := L'.contDiff.comp (hE.comp ((contDiff_id (𝕜 := ℝ) (E := ℝ)).smul
      (contDiff_const (c := e Y))))
    convert h using 1
    funext t
    change L (e.symm (NormedSpace.exp (e (t • Y)))) = L (e.symm (NormedSpace.exp (t • e Y)))
    rw [_root_.map_smul]
  have hS := D.injective_algebraMap_real
  cases v with
  | unit i =>
    exact hexp X ((Algebra.TensorProduct.basis ℝ D.rationalBasis).coord i)
  | unitInv i =>
    have h := hexp (-(X : ℝ ⊗[ℚ] A)) ((Algebra.TensorProduct.basis ℝ D.rationalBasis).coord i)
    convert h using 1
    funext t
    change ((Algebra.TensorProduct.basis ℝ D.rationalBasis).coord i)
        (D.realExp C (-(t • (X : ℝ ⊗[ℚ] A)))) =
      ((Algebra.TensorProduct.basis ℝ D.rationalBasis).coord i)
        (D.realExp C (t • -(X : ℝ ⊗[ℚ] A)))
    rw [smul_neg]
  | multiplier =>
    have h : (fun t : ℝ => D.rationalInvolution.similitudeValues D.rationalBasis
        (D.pointsExp C (t • X)) .multiplier) = fun t : ℝ =>
          Real.exp (t * (D.rationalInvolution.baseChange ℝ).lieMultiplier hS X) := by
      funext t
      change Real.exp ((D.rationalInvolution.baseChange ℝ).lieMultiplier hS (t • X)) = _
      rw [LinearMap.map_smul, smul_eq_mul]
    rw [h]
    exact Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  | multiplierInv =>
    have h : (fun t : ℝ => D.rationalInvolution.similitudeValues D.rationalBasis
        (D.pointsExp C (t • X)) .multiplierInv) = fun t : ℝ =>
          Real.exp (-(t * (D.rationalInvolution.baseChange ℝ).lieMultiplier hS X)) := by
      funext t
      change Real.exp (-(D.rationalInvolution.baseChange ℝ).lieMultiplier hS (t • X)) = _
      rw [LinearMap.map_smul, smul_eq_mul]
    rw [h]
    exact Real.contDiff_exp.comp (contDiff_id.mul contDiff_const).neg

end Exp

variable {d : ℕ}

/-- **The path `t ↦ exp(tX)`** in the infinite adelic points of the similitude group. -/
def pointsExpPath (X : D.realLieAlgebra) :
    ℝ → InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme :=
  fun t => D.infiniteAdelicPointsContinuousEquiv.symm (D.pointsExp C (t • X))

theorem pointsExpPath_zero (X : D.realLieAlgebra) : D.pointsExpPath C X 0 = 1 := by
  rw [pointsExpPath, zero_smul, pointsExp_zero, _root_.map_one]

/-- The path `t ↦ exp(tX)` is smooth for the Library's manifold structure on the infinite adelic
points. -/
theorem contMDiff_pointsExpPath (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (X : D.realLieAlgebra) :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) ∞
      (D.pointsExpPath C X) := by
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  apply (InfiniteAdelicGroupPoints.contMDiff_iff_coordinateSmooth ℚ D.rationalGroupScheme
    𝓘(ℝ, ℝ) hsmooth _).mpr
  have hfun : D.pointsExpPath C X = fun t : ℝ =>
      (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
        (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).symm
        (D.rationalInvolution.pointsMap
          RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom
          (D.pointsExp C (t • X))) :=
    funext fun t => D.infiniteAdelicPointsContinuousEquiv_symm_apply _
  rw [hfun]
  exact D.rationalInvolution.coordinateSmooth_of_contDiff D.rationalBasis
    (fun t : ℝ => D.pointsExp C (t • X)) (D.contDiff_similitudeValues_pointsExp C X)

/-- **The adelic Lie vector of `X ∈ 𝔤`**: the velocity at `0` of `t ↦ exp(tX)` in the infinite
adelic points, an element of the Lie algebra of that Lie group. -/
def adelicLieVector (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (X : D.realLieAlgebra) :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
  letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  leftPathVelocity (D.pointsExpPath C X) 0

/-- **Right derivatives are orbit derivatives.** For a smooth function `f` on the infinite adelic
points and `X ∈ 𝔤`, the right derivative `R_X` of `f` transported to `GG(ℝ)` is the orbit
derivative of `f` in the direction of the adelic Lie vector of `X`. -/
theorem rightDerivative_comp_symm
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) (X : D.realLieAlgebra)
    {f : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme → ℂ}
    (hf : letI := fun v : NumberField.InfinitePlace ℚ =>
        InfinitePlaceGroupPoints.completionRCLike ℚ v
      letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
      ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℂ) ∞ f)
    (g : D.rationalInvolution.Points ℝ) :
    letI := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    D.rightDerivative C X (fun x => f (D.infiniteAdelicPointsContinuousEquiv.symm x)) g =
      groupDirectionalValue 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
        (D.adelicLieVector C hsmooth X) f (D.infiniteAdelicPointsContinuousEquiv.symm g) := by
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  let e := D.infiniteAdelicPointsContinuousEquiv
  let c : ℝ → InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme :=
    fun t => e.symm g * D.pointsExpPath C X t
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) ∞ c :=
    contMDiff_const.mul (D.contMDiff_pointsExpPath C hsmooth X)
  have hc0 : c 0 = e.symm g := by
    change e.symm g * D.pointsExpPath C X 0 = e.symm g
    rw [pointsExpPath_zero, mul_one]
  have hd := hasDerivAt_comp_path (f := f) (c := c) (t := 0)
    (hf.mdifferentiable (by simp) (c 0)) (hc.mdifferentiable (by simp) 0)
  have hfun : (fun s => f (c s)) =
      fun t : ℝ => f (e.symm (g * D.pointsExp C (t • X))) := by
    funext t
    change f (e.symm g * e.symm (D.pointsExp C (t • X))) = _
    rw [_root_.map_mul]
  have hv : leftPathVelocity c 0 = D.adelicLieVector C hsmooth X := by
    have hpath : (fun s : ℝ => (c 0)⁻¹ * c s) =
        fun s : ℝ => (D.pointsExpPath C X 0)⁻¹ * D.pointsExpPath C X s := by
      funext s
      rw [hc0, pointsExpPath_zero, inv_one, one_mul]
      change (e.symm g)⁻¹ * (e.symm g * D.pointsExpPath C X s) = _
      rw [inv_mul_cancel_left]
    exact congrArg (fun φ : ℝ → InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) φ 0 (1 : ℝ)) hpath
  rw [hfun, hv, hc0] at hd
  exact hd.deriv

end Langlands.Shimura.CentralSimpleUnitaryData
