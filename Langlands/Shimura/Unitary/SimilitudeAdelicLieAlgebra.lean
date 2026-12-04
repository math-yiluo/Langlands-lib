import Langlands.Shimura.Unitary.SimilitudeAdelicDerivative
import Langlands.Geometry.Manifold.LinearAdjointDifferential
import Langlands.Geometry.Manifold.SmoothGroupHomLie

/-! # The Lie algebra of the Harris similitude group at infinity

Let `D` be central simple algebra data with Harris signature charts `C`, and assume that the
similitude group scheme `D.rationalGroupScheme` is smooth of relative dimension `d` over `ℚ`.
The infinite adelic points `GG(𝔸_{ℚ,∞})` then carry the Library's Lie group structure, and
`D.infiniteAdelicPointsContinuousEquiv` identifies them with `GG(ℝ)`.

For an isomorphism `M` of real algebras from `ℝ ⊗_ℚ A` onto a normed algebra `𝔄`,
`CentralSimpleUnitaryData.infiniteRealizationHom D M` is the linear realization `x ↦ M(x)` of
`GG(𝔸_{ℚ,∞})` in `𝔄`; it is smooth (`contMDiff_infiniteRealizationHom`). Its derivative at the
identity is injective (`injective_realizationTangent`), sends the velocity of `t ↦ exp(tX)` to
`M X` (`realizationTangent_adelicLieVector`) and takes values in the image of the real Lie algebra
`𝔤 = D.realLieAlgebra` (`symm_realizationTangent_mem`). Consequently `X ↦ adelicLieVector X`
is an isomorphism of real Lie algebras `D.adelicLieEquiv C hsmooth` from `𝔤` onto Mathlib's
Lie algebra `GroupLieAlgebra` of `GG(𝔸_{ℚ,∞})`, the tangent space at the identity with the
bracket obtained from the associated left-invariant vector fields.

See `SimilitudeAdelicLieAlgebra.md`.
-/

noncomputable section

open scoped Classical TensorProduct ContDiff Topology Manifold CategoryTheory.MonObj
open Set NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.Geometry.Manifold

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {d : ℕ}

/-! ### Smoothness of the coordinates -/

omit [IsScalarTower E K A] in
/-- The affine point over `𝔸_{ℚ,∞}` of an infinite adelic point is the image of its real point. -/
theorem affinePointsEquiv_eq_pointsMap (x : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
        (CommAlgCat.of ℚ (InfiniteAdeles ℚ)) x =
      D.rationalInvolution.pointsMap
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom
        (D.infiniteAdelicPointsContinuousEquiv x) := by
  have h :=
    D.infiniteAdelicPointsContinuousEquiv_symm_apply (D.infiniteAdelicPointsContinuousEquiv x)
  rw [ContinuousMulEquiv.symm_apply_apply] at h
  conv_lhs => rw [h]
  exact (SchemeModel.affinePointsEquiv D.rationalBasis D.rationalInvolution
    (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).apply_symm_apply _

/-- The real component at the unique infinite place of `ℚ` of the mixed space. -/
def mixedRealComponent : mixedEmbedding.mixedSpace ℚ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : {w : NumberField.InfinitePlace ℚ // w.IsReal} => ℝ)
    ⟨Rat.infinitePlace, Rat.isReal_infinitePlace⟩).comp
    (ContinuousLinearMap.fst ℝ _ ({w : NumberField.InfinitePlace ℚ // w.IsComplex} → ℂ))

theorem mixedRealComponent_ringEquiv_mixedSpace (t : ℝ) :
    mixedRealComponent (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
      (RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv t)) = t := by
  rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply]
  change NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
    (RationalRealAdelicPoints.infiniteRealAlgebraMap t Rat.infinitePlace) = t
  rw [RationalRealAdelicPoints.infiniteRealAlgebraMap_apply_infinitePlace]
  exact (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    Rat.isReal_infinitePlace).apply_symm_apply t

omit [IsScalarTower E K A] in
/-- **Smooth coordinates.** The coordinates of the real point of an infinite adelic point (of
the unit, of its inverse, the multiplier and its inverse) are smooth functions on the manifold
`GG(𝔸_{ℚ,∞})`. -/
theorem contMDiff_similitudeValues
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (v : SimilitudeVariable (Fin (Module.finrank ℚ A))) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℝ) ∞
      (fun x => D.rationalInvolution.similitudeValues D.rationalBasis
        (D.infiniteAdelicPointsContinuousEquiv x) v) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  have hid := (InfiniteAdelicGroupPoints.contMDiff_iff_coordinateSmooth ℚ D.rationalGroupScheme
    𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) hsmooth id).mp contMDiff_id
  have h := mixedRealComponent.contDiff.contMDiff.comp
    (hid (SchemeModel.variableFunction D.rationalBasis D.rationalInvolution v))
  convert h using 1
  funext x
  change _ = mixedRealComponent (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
    (D.rationalGroupScheme.affinePointEvaluation (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ)) x
      (SchemeModel.variableFunction D.rationalBasis D.rationalInvolution v)))
  rw [SchemeModel.affinePointEvaluation_variableFunction D.rationalBasis D.rationalInvolution
    (InfiniteAdeles ℚ) x v, D.affinePointsEquiv_eq_pointsMap x,
    D.rationalInvolution.similitudeValues_pointsMap D.rationalBasis]
  exact (mixedRealComponent_ringEquiv_mixedSpace _).symm

/-! ### Linear realizations -/

section Realization

variable {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄] (M : ℝ ⊗[ℚ] A ≃ₐ[ℝ] 𝔄)

omit [IsScalarTower E K A] in
theorem realElement_infiniteAdelicPointsContinuousEquiv_one :
    (D.infiniteAdelicPointsContinuousEquiv 1).realElement = 1 := by
  rw [_root_.map_one]
  rfl

/-- **The linear realization** of the infinite adelic points of the similitude group through an
isomorphism `M` of real algebras from `ℝ ⊗_ℚ A` onto a normed algebra: the algebra coordinate of
the corresponding real point, transported by `M`. -/
def infiniteRealizationHom : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme →* 𝔄 where
  toFun x := M (D.infiniteAdelicPointsContinuousEquiv x).realElement
  map_one' := by
    rw [realElement_infiniteAdelicPointsContinuousEquiv_one, _root_.map_one]
  map_mul' x y := by
    rw [_root_.map_mul, Points.realElement_mul, _root_.map_mul]

omit [IsScalarTower E K A] in
theorem infiniteRealizationHom_apply (x : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
    D.infiniteRealizationHom M x = M (D.infiniteAdelicPointsContinuousEquiv x).realElement :=
  rfl

omit [IsScalarTower E K A] in
/-- The linear realization is smooth. -/
theorem contMDiff_infiniteRealizationHom
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄) ∞
      (fun x => D.infiniteRealizationHom M x) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let B := Algebra.TensorProduct.basis ℝ D.rationalBasis
  let Lr : (Fin (Module.finrank ℚ A) → ℝ) →L[ℝ] 𝔄 :=
    LinearMap.toContinuousLinearMap (M.toLinearEquiv.toLinearMap ∘ₗ B.equivFun.symm.toLinearMap)
  have hv : ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      𝓘(ℝ, Fin (Module.finrank ℚ A) → ℝ) ∞
      (fun x i => D.rationalInvolution.similitudeValues D.rationalBasis
        (D.infiniteAdelicPointsContinuousEquiv x) (.unit i)) :=
    contMDiff_pi_module_iff.mpr fun i => D.contMDiff_similitudeValues hsmooth (.unit i)
  have h := Lr.contDiff.contMDiff.comp hv
  convert h using 1
  funext x
  change M (D.infiniteAdelicPointsContinuousEquiv x).realElement =
    M (B.equivFun.symm fun i => D.rationalInvolution.similitudeValues
      D.rationalBasis (D.infiniteAdelicPointsContinuousEquiv x) (.unit i))
  congr 1
  rw [eq_comm, LinearEquiv.symm_apply_eq]
  funext i
  rw [Module.Basis.equivFun_apply]
  rfl

/-- **The tangent map of a linear realization** at the identity, from the Lie algebra of
`GG(𝔸_{ℚ,∞})` to the normed algebra `𝔄`. -/
def realizationTangent (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
        (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) →L[ℝ] 𝔄 :=
  letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  LinearAdjoint.tangent (D.infiniteRealizationHom M)

/-- The tangent map of a linear realization sends the velocity of `t ↦ exp(tX)` to `M X`. -/
theorem realizationTangent_adelicLieVector
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) (X : D.realLieAlgebra) :
    D.realizationTangent M hsmooth (D.adelicLieVector C hsmooth X) = M (X : ℝ ⊗[ℚ] A) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  have hr := D.contMDiff_infiniteRealizationHom M hsmooth
  have hp := D.contMDiff_pointsExpPath C hsmooth X
  have hv : D.adelicLieVector C hsmooth X =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
        (D.pointsExpPath C X) 0 (1 : ℝ) := by
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      (fun s => (D.pointsExpPath C X 0)⁻¹ * D.pointsExpPath C X s) 0 (1 : ℝ) = _
    have hfun : (fun s => (D.pointsExpPath C X 0)⁻¹ * D.pointsExpPath C X s) =
        D.pointsExpPath C X := by
      funext s
      rw [pointsExpPath_zero, inv_one, one_mul]
    exact congrArg (fun φ : ℝ → InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme =>
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) φ 0 (1 : ℝ)) hfun
  rw [hv]
  change mvfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
    (fun g => D.infiniteRealizationHom M g) 1
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
        (D.pointsExpPath C X) 0 (1 : ℝ)) = _
  have hcomp := mvfderiv_comp_apply_of_eq 0 (hr.mdifferentiableAt (by simp))
    (hp.mdifferentiableAt (by simp)) (D.pointsExpPath_zero C X) (1 : ℝ)
  refine hcomp.symm.trans ?_
  let c := (Algebra.TensorProduct.basis ℝ D.rationalBasis).equivFun
  let P : (Fin (Module.finrank ℚ A) → ℝ) →L[ℝ] 𝔄 :=
    LinearMap.toContinuousLinearMap (M.toLinearEquiv.toLinearMap ∘ₗ c.symm.toLinearMap)
  have hP (y : ℝ ⊗[ℚ] A) : P (c (1 * y)) = M y := by
    change M (c.symm (c (1 * y))) = M y
    rw [LinearEquiv.symm_apply_apply, one_mul]
  have hfun : ((fun g => D.infiniteRealizationHom M g) ∘ D.pointsExpPath C X) =
      fun t : ℝ => P (c (1 * D.realExp C (t • (X : ℝ ⊗[ℚ] A)))) := by
    funext t
    rw [hP]
    change M (D.infiniteAdelicPointsContinuousEquiv
      (D.infiniteAdelicPointsContinuousEquiv.symm (D.pointsExp C (t • X)))).realElement = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  have hd := P.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (D.hasDerivAt_coordinates_mul_realExp C c 1 (X : ℝ ⊗[ℚ] A))
  rw [hP] at hd
  rw [hfun, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ => P (c (1 * D.realExp C (t • (X : ℝ ⊗[ℚ] A))))) 0 1 = _
  rw [fderiv_apply_one_eq_deriv]
  exact hd.deriv

omit [IsScalarTower E K A] in
/-- **The tangent map of a linear realization is injective.** A smooth function on
`GG(𝔸_{ℚ,∞})` is near the identity a smooth function of the algebra coordinate, so a tangent
vector killed by the tangent map is killed by every smooth function, and is zero. -/
theorem injective_realizationTangent
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    Function.Injective (D.realizationTangent M hsmooth) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  have : Module.Finite ℚ A := D.finite_rat
  have : FiniteDimensional ℝ 𝔄 := Module.Finite.equiv M.toLinearEquiv
  let e := D.infiniteAdelicPointsContinuousEquiv
  let r := D.infiniteRealizationHom M
  have hr := D.contMDiff_infiniteRealizationHom M hsmooth
  rw [injective_iff_map_eq_zero]
  intro Z hZ
  apply eq_zero_of_forall_mvfderiv_eq_zero 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
    (1 : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) Z
  intro f hf
  have hplot : D.rationalGroupScheme.IsPlotSmooth (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ))
      (B := mixedEmbedding.mixedSpace ℚ) (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
      (fun x => (fun g => f (e.symm g)) (e x)) := by
    have hfe : (fun x => (fun g => f (e.symm g)) (e x)) = f :=
      funext fun x => by simp only [ContinuousMulEquiv.symm_apply_apply]
    rw [hfe]
    exact (InfiniteAdelicGroupPoints.isPlotSmooth_iff_contMDiff ℚ D.rationalGroupScheme hsmooth
      f).mpr hf
  have hS := D.isSmoothReal_of_isPlotSmooth (f := fun g => f (e.symm g)) hplot
  let c := (Algebra.TensorProduct.basis ℝ D.rationalBasis).equivFun
  obtain ⟨Ω, F, hΩ, h1, hF, hfF⟩ := hS _ c 1
  let Lc : 𝔄 →L[ℝ] (Fin (Module.finrank ℚ A) → ℝ) :=
    LinearMap.toContinuousLinearMap (c.toLinearMap ∘ₗ M.symm.toLinearEquiv.toLinearMap)
  have hLc (x : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :
      Lc (r x) = c (e x).realElement := by
    change c (M.symm (M (e x).realElement)) = _
    rw [AlgEquiv.symm_apply_apply]
  have hmem : (1 : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) ∈
      {x | Lc (r x) ∈ Ω} := by
    change Lc (r 1) ∈ Ω
    rw [hLc, realElement_infiniteAdelicPointsContinuousEquiv_one]
    exact h1
  have hopen : IsOpen {x : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme | Lc (r x) ∈ Ω} :=
    hΩ.preimage (Lc.continuous.comp hr.continuous)
  have hev : f =ᶠ[𝓝 1] fun x => F (Lc (r x)) := by
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have hx' : c (e x).realElement ∈ Ω := by
      rw [← hLc]
      exact hx
    have h := hfF (e x) hx'
    simp only [ContinuousMulEquiv.symm_apply_apply] at h
    rw [hLc]
    exact h
  have hFd : DifferentiableAt ℝ F (Lc (r 1)) :=
    (hF.differentiableOn (by simp)).differentiableAt (hΩ.mem_nhds hmem)
  have hr1 : HasMFDerivAt 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄)
      (fun x => r x) 1
      (mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄) (fun x => r x) 1) :=
    (hr.mdifferentiableAt (by simp)).hasMFDerivAt
  have hg := (hFd.hasFDerivAt.hasMFDerivAt).comp 1 (Lc.hasMFDerivAt.comp 1 hr1)
  have hf' := hg.congr_of_eventuallyEq hev
  have hZ' : mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄)
      (fun x => r x) 1 Z = 0 := hZ
  simp only [mvfderiv]
  rw [hf'.mfderiv]
  change fderiv ℝ F (Lc (r 1)) (Lc (mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      𝓘(ℝ, 𝔄) (fun x => r x) 1 Z)) = 0
  rw [hZ']
  change fderiv ℝ F (Lc (r 1)) (Lc (0 : 𝔄)) = 0
  rw [_root_.map_zero, _root_.map_zero]

omit [IsScalarTower E K A] in
/-- **The tangent map of a linear realization lands in `𝔤`.** Differentiating
`x τ(x) = ν(x) · 1` at the identity shows that `W = M⁻¹(T Z)` satisfies `W + τ(W) ∈ ℝ · 1`. -/
theorem symm_realizationTangent_mem
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (Z : letI := fun w : NumberField.InfinitePlace ℚ =>
        InfinitePlaceGroupPoints.completionRCLike ℚ w
      letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
      GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
        (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)) :
    M.symm (D.realizationTangent M hsmooth Z) ∈ D.realLieAlgebra := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  have : Module.Finite ℚ A := D.finite_rat
  have : FiniteDimensional ℝ 𝔄 := Module.Finite.equiv M.toLinearEquiv
  let e := D.infiniteAdelicPointsContinuousEquiv
  let r := D.infiniteRealizationHom M
  let τ := D.rationalInvolution.baseChange ℝ
  have hr := D.contMDiff_infiniteRealizationHom M hsmooth
  let τ' : 𝔄 →L[ℝ] 𝔄 :=
    LinearMap.toContinuousLinearMap
      (M.toLinearEquiv.toLinearMap ∘ₗ τ.linear ∘ₗ M.symm.toLinearEquiv.toLinearMap)
  have hτ' (y : ℝ ⊗[ℚ] A) : τ' (M y) = M (τ y) := by
    change M (τ.linear (M.symm (M y))) = _
    rw [AlgEquiv.symm_apply_apply]
  let ν : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme → ℝ := fun x =>
    D.rationalInvolution.similitudeValues D.rationalBasis (e x) .multiplier
  have hν := D.contMDiff_similitudeValues hsmooth .multiplier
  have hm : (fun x => r x * τ' (r x)) = fun x => ν x • (1 : 𝔄) := by
    funext x
    have hx := ((τ.mem_similitudes_iff _).mp (e x).2)
    change M (e x).realElement * τ' (M (e x).realElement) = _
    rw [hτ', ← _root_.map_mul]
    change M ((((e x).1.1 : (ℝ ⊗[ℚ] A)ˣ) : ℝ ⊗[ℚ] A) * τ (((e x).1.1 : (ℝ ⊗[ℚ] A)ˣ))) = _
    rw [hx, Algebra.algebraMap_eq_smul_one, _root_.map_smul, _root_.map_one]
    rfl
  have hr1 : HasMFDerivAt 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄)
      (fun x => r x) 1
      (mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄) (fun x => r x) 1) :=
    (hr.mdifferentiableAt (by simp)).hasMFDerivAt
  have hν1 : HasMFDerivAt 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℝ) ν 1
      (mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℝ) ν 1) :=
    (hν.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd1 := hr1.mul' (τ'.hasMFDerivAt.comp 1 hr1)
  have hd1' := hd1.congr_of_eventuallyEq
    (Filter.EventuallyEq.of_eq (l := 𝓝 (1 : InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme))
      hm.symm)
  let S : ℝ →L[ℝ] 𝔄 := (ContinuousLinearMap.id ℝ ℝ).smulRight 1
  have hd2 : HasMFDerivAt 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄)
      (fun x => ν x • (1 : 𝔄)) 1
      (S.comp (mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℝ) ν 1)) :=
    S.hasMFDerivAt.comp 1 hν1
  have heq0 := congrArg (fun T => T Z) (hd1'.mfderiv.symm.trans hd2.mfderiv)
  have hr1' : r 1 = 1 := _root_.map_one r
  let T : 𝔄 :=
    mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, 𝔄) (fun x => r x) 1 Z
  let c : ℝ := mfderiv 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) 𝓘(ℝ, ℝ) ν 1 Z
  have heq : r 1 • τ' T + T * τ' (r 1) = S c := heq0
  rw [hr1', one_smul] at heq
  have hτ'1 : τ' 1 = 1 := by
    rw [← _root_.map_one M, hτ', τ.map_one]
  rw [hτ'1, mul_one] at heq
  rw [mem_similitudeLieAlgebra_iff]
  refine ⟨c, ?_⟩
  apply M.injective
  set W := M.symm (D.realizationTangent M hsmooth Z) with hW
  have hMW : M W = T := by
    rw [hW, AlgEquiv.apply_symm_apply]
    rfl
  rw [_root_.map_add, ← hτ', hMW, add_comm, heq, Algebra.algebraMap_eq_smul_one,
    _root_.map_smul, _root_.map_one]
  rfl

/-- The tangent map of a linear realization carries the bracket of two adelic Lie vectors to
`M` of the bracket in `𝔤`. -/
theorem realizationTangent_adelicLieVector_lie
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) (X Y : D.realLieAlgebra) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
    D.realizationTangent M hsmooth
        ⁅D.adelicLieVector C hsmooth X, D.adelicLieVector C hsmooth Y⁆ =
      M ((⁅X, Y⁆ : D.realLieAlgebra) : ℝ ⊗[ℚ] A) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
  change LinearAdjoint.tangent (D.infiniteRealizationHom M)
    ⁅D.adelicLieVector C hsmooth X, D.adelicLieVector C hsmooth Y⁆ = _
  rw [LinearAdjoint.tangent_lie (D.infiniteRealizationHom M)
    (D.contMDiff_infiniteRealizationHom M hsmooth)]
  change D.realizationTangent M hsmooth (D.adelicLieVector C hsmooth X) *
      D.realizationTangent M hsmooth (D.adelicLieVector C hsmooth Y) -
    D.realizationTangent M hsmooth (D.adelicLieVector C hsmooth Y) *
      D.realizationTangent M hsmooth (D.adelicLieVector C hsmooth X) = _
  have hb : ((⁅X, Y⁆ : D.realLieAlgebra) : ℝ ⊗[ℚ] A) =
      (X : ℝ ⊗[ℚ] A) * (Y : ℝ ⊗[ℚ] A) - (Y : ℝ ⊗[ℚ] A) * (X : ℝ ⊗[ℚ] A) :=
    rfl
  rw [realizationTangent_adelicLieVector, realizationTangent_adelicLieVector, hb,
    _root_.map_sub, _root_.map_mul, _root_.map_mul]

/-- **The Lie algebra isomorphism through a linear realization.** The map
`X ↦ adelicLieVector X` is an isomorphism of real Lie algebras from `D.realLieAlgebra` onto the
Lie algebra of `GG(𝔸_{ℚ,∞})`; the inverse is `M⁻¹` of the tangent map of the realization. -/
def adelicLieEquivOfRealization
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
    D.realLieAlgebra ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
  letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
  { toFun := D.adelicLieVector C hsmooth
    map_add' := fun X Y => D.injective_realizationTangent M hsmooth (by
      rw [_root_.map_add, realizationTangent_adelicLieVector, realizationTangent_adelicLieVector,
        realizationTangent_adelicLieVector, ← _root_.map_add]
      rfl)
    map_smul' := fun t X => D.injective_realizationTangent M hsmooth (by
      rw [_root_.map_smul, realizationTangent_adelicLieVector, realizationTangent_adelicLieVector,
        ← _root_.map_smul]
      rfl)
    map_lie' := fun {X Y} => D.injective_realizationTangent M hsmooth
      ((D.realizationTangent_adelicLieVector C M hsmooth _).trans
        (D.realizationTangent_adelicLieVector_lie C M hsmooth X Y).symm)
    invFun := fun Z => ⟨M.symm (D.realizationTangent M hsmooth Z),
      D.symm_realizationTangent_mem M hsmooth Z⟩
    left_inv := fun X => by
      apply Subtype.ext
      change M.symm (D.realizationTangent M hsmooth (D.adelicLieVector C hsmooth X)) = X
      rw [realizationTangent_adelicLieVector, AlgEquiv.symm_apply_apply]
    right_inv := fun Z => by
      apply D.injective_realizationTangent M hsmooth
      change D.realizationTangent M hsmooth (D.adelicLieVector C hsmooth
        ⟨M.symm (D.realizationTangent M hsmooth Z), D.symm_realizationTangent_mem M hsmooth Z⟩) = _
      rw [realizationTangent_adelicLieVector]
      exact AlgEquiv.apply_symm_apply _ _ }

end Realization

/-! ### The Lie algebra isomorphism -/

section LieEquiv

/-- The left regular representation of `ℝ ⊗_ℚ A` on its coordinates in the basis `1 ⊗ b`. -/
def regularRealization :
    ℝ ⊗[ℚ] A →ₐ[ℝ] ((Fin (Module.finrank ℚ A) → ℝ) →L[ℝ] (Fin (Module.finrank ℚ A) → ℝ)) :=
  ((Module.End.toContinuousLinearMap (Fin (Module.finrank ℚ A) → ℝ)).toAlgHom.comp
    (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin (Module.finrank ℚ A))).toAlgHom).comp
    (Algebra.leftMulMatrix (Algebra.TensorProduct.basis ℝ D.rationalBasis))

omit [NumberField E] [IsScalarTower E K A] [IsScalarTower ℚ E A] in
theorem injective_regularRealization : Function.Injective D.regularRealization :=
  ((Module.End.toContinuousLinearMap (Fin (Module.finrank ℚ A) → ℝ)).injective.comp
    (Matrix.toLinAlgEquiv' (R := ℝ) (n := Fin (Module.finrank ℚ A))).injective).comp
    (Algebra.leftMulMatrix_injective (Algebra.TensorProduct.basis ℝ D.rationalBasis))

/-- `ℝ ⊗_ℚ A` as the normed algebra of its left multiplication operators on coordinates. -/
def regularRealizationEquiv : ℝ ⊗[ℚ] A ≃ₐ[ℝ] D.regularRealization.range :=
  AlgEquiv.ofInjective _ D.injective_regularRealization

/-- **The Lie algebra of `GG(𝔸_{ℚ,∞})` is `𝔤`.** The map `X ↦ adelicLieVector X`, the velocity
at `0` of `t ↦ exp(tX)`, is an isomorphism of real Lie algebras from `D.realLieAlgebra` onto
Mathlib's Lie algebra of the infinite adelic points: their tangent space at the identity, with
the bracket obtained from the associated left-invariant vector fields. -/
def adelicLieEquiv (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
    D.realLieAlgebra ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) :=
  D.adelicLieEquivOfRealization C (𝔄 := D.regularRealization.range) D.regularRealizationEquiv
    hsmooth

theorem adelicLieEquiv_apply (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (X : D.realLieAlgebra) :
    D.adelicLieEquiv C hsmooth X = D.adelicLieVector C hsmooth X :=
  rfl

/-- In every linear realization `M`, the tangent map sends `adelicLieEquiv X` to `M X`. -/
theorem realizationTangent_adelicLieEquiv {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]
    (M : ℝ ⊗[ℚ] A ≃ₐ[ℝ] 𝔄)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom) (X : D.realLieAlgebra) :
    D.realizationTangent M hsmooth (D.adelicLieEquiv C hsmooth X) = M (X : ℝ ⊗[ℚ] A) :=
  D.realizationTangent_adelicLieVector C M hsmooth X

/-- In every linear realization `M`, the inverse of `adelicLieEquiv` is `M⁻¹` of the tangent
map. -/
theorem adelicLieEquiv_symm_apply {𝔄 : Type*} [NormedRing 𝔄] [NormedAlgebra ℝ 𝔄]
    (M : ℝ ⊗[ℚ] A ≃ₐ[ℝ] 𝔄)
    (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
    (Z : letI := fun w : NumberField.InfinitePlace ℚ =>
        InfinitePlaceGroupPoints.completionRCLike ℚ w
      letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
      GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
        (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme)) :
    letI := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
    (((D.adelicLieEquiv C hsmooth).symm Z : D.realLieAlgebra) : ℝ ⊗[ℚ] A) =
      M.symm (D.realizationTangent M hsmooth Z) := by
  let := fun w : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ w
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ D.rationalGroupScheme hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ D.rationalGroupScheme hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints ℚ D.rationalGroupScheme) := LieGroup.of_le (n := ∞) (by simp)
  apply M.injective
  rw [AlgEquiv.apply_symm_apply, ← D.realizationTangent_adelicLieEquiv C M hsmooth,
    LieEquiv.apply_symm_apply]

end LieEquiv

end Langlands.Shimura.CentralSimpleUnitaryData
