import Langlands.Shimura.Unitary.SimilitudeLocalRetraction
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.GroupScheme.AffinePointSmoothFunctions
import Langlands.Automorphic.CuspidalWhittaker.AdelicCharacter
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Ring.Lemmas

/-! # Plot-smooth functions on the real similitude points are smooth

Let `σ` be an involution of a finite-dimensional nontrivial `ℚ`-algebra `A`, with a basis `b`,
and let `G = SchemeModel.groupScheme b σ` be its similitude group scheme. The real points
`σ.Points ℝ` are the points of `G` over the rational infinite adeles
(`AlgebraInvolution.infiniteRealPoint`, through `ℝ ≅ 𝔸_{ℚ,∞}`).

`AlgebraInvolution.isSmoothReal_of_isPlotSmooth`: a function `f` on `σ.Points ℝ` whose pullback
to the affine points of `G` over `𝔸_{ℚ,∞}` is plot-smooth (smooth along every coordinate-smooth
family, `GroupScheme.IsPlotSmooth`, with the coefficient map to the mixed space `ℝ^{r₁} × ℂ^{r₂}`)
is smooth in linear coordinates of `ℝ ⊗_ℚ A` (`AlgebraInvolution.IsSmoothReal`).
`CentralSimpleUnitaryData.isSmoothReal_of_isPlotSmooth` states this for the Harris similitude
group and its real points `D.infiniteAdelicPointsContinuousEquiv`.

See `SimilitudePlotSmooth.md`.
-/

noncomputable section

open scoped Classical TensorProduct ContDiff Topology Manifold CategoryTheory.MonObj
open Set MvPolynomial NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global

variable {A : Type} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-! ### Real points from a normed model of `ℝ ⊗_ℚ A` -/

section ModelPoint

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄] (e : ℝ ⊗[ℚ] A ≃ₐ[ℝ] 𝔄)

/-- The real similitude with algebra coordinate `e⁻¹(x)` and multiplier `c`, for a unit `x` of a
real algebra `𝔄 ≅ ℝ ⊗_ℚ A` with `x · e(σ(e⁻¹ x)) = c · 1` and `c ≠ 0`. -/
def modelPoint (x : 𝔄) (hx : IsUnit x) (c : ℝ) (hc : c ≠ 0)
    (hxc : x * e (σ.baseChange ℝ (e.symm x)) = algebraMap ℝ 𝔄 c) : σ.Points ℝ :=
  ⟨(⟨e.symm x, e.symm (Ring.inverse x),
      by rw [← _root_.map_mul, Ring.mul_inverse_cancel x hx, _root_.map_one],
      by rw [← _root_.map_mul, Ring.inverse_mul_cancel x hx, _root_.map_one]⟩, Units.mk0 c hc),
    ((σ.baseChange ℝ).mem_similitudes_iff _).mpr (by
      apply e.injective
      change e (e.symm x * σ.baseChange ℝ (e.symm x)) = e (algebraMap ℝ (ℝ ⊗[ℚ] A) c)
      rw [_root_.map_mul, e.apply_symm_apply, AlgEquiv.commutes]
      exact hxc)⟩

@[simp] theorem modelPoint_realElement (x : 𝔄) (hx : IsUnit x) (c : ℝ) (hc : c ≠ 0)
    (hxc : x * e (σ.baseChange ℝ (e.symm x)) = algebraMap ℝ 𝔄 c) :
    (σ.modelPoint e x hx c hc hxc).realElement = e.symm x :=
  rfl

/-- A real point is the model point of its own coordinate and multiplier. -/
theorem modelPoint_eq {g : σ.Points ℝ} (x : 𝔄) (hx : IsUnit x) (c : ℝ) (hc : c ≠ 0)
    (hxc : x * e (σ.baseChange ℝ (e.symm x)) = algebraMap ℝ 𝔄 c)
    (hgx : e g.realElement = x) (hgc : ((g.1.2 : ℝˣ) : ℝ) = c) :
    σ.modelPoint e x hx c hc hxc = g := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change e.symm x = g.realElement
    rw [← hgx, AlgEquiv.symm_apply_apply]
  · apply Units.ext
    exact hgc.symm

end ModelPoint

/-! ### Coordinates of real points along coefficient maps -/

section Values

variable {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ A)

/-- The coordinates of a point after a change of coefficients are the images of its
coordinates. -/
theorem similitudeValues_pointsMap {S T : Type} [CommRing S] [Algebra ℚ S] [CommRing T]
    [Algebra ℚ T] (φ : S →ₐ[ℚ] T) (g : σ.Points S) :
    σ.similitudeValues b (σ.pointsMap φ g) = fun v => φ (σ.similitudeValues b g v) := by
  funext v
  cases v with
  | unit i => exact coordinate_changeCoefficients b φ _ i
  | unitInv i => exact coordinate_changeCoefficients b φ _ i
  | multiplier => rfl
  | multiplierInv => rfl

/-- **The real point of an infinite adelic point**: an affine point of the similitude group
scheme over the rational infinite adeles `𝔸_{ℚ,∞}`, as a real similitude through
`𝔸_{ℚ,∞} ≅ ℝ`. -/
def infiniteRealPoint
    (x : (SchemeModel.groupScheme b σ).affinePoints (CommAlgCat.of ℚ (InfiniteAdeles ℚ))) :
    σ.Points ℝ :=
  σ.pointsMap RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom
    (SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ (InfiniteAdeles ℚ)) x)

theorem infiniteRealPoint_symm (g : σ.Points ℝ) :
    σ.infiniteRealPoint b ((SchemeModel.affinePointsEquiv b σ
      (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).symm
        (σ.pointsMap RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom
          g)) = g := by
  refine (congrArg
    (σ.pointsMap RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom)
    ((SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).apply_symm_apply
      (σ.pointsMap RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom
        g))).trans ?_
  rw [pointsMap_apply_apply,
    show RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom.comp
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom =
        AlgHom.id ℚ ℝ from
      AlgHom.ext fun t =>
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm_apply_apply t,
    pointsMap_id]
  rfl

end Values

/-! ### Plot-smooth functions are smooth -/

section Smooth

variable [Module.Finite ℚ A] {κ : Type} [Fintype κ] (b : Module.Basis κ ℚ A)

/-- **Plot-smooth functions are smooth, given a normed model.** Let `e : ℝ ⊗_ℚ A ≅ 𝔄` be an
isomorphism with a complete normed real algebra. A function on `σ.Points ℝ` whose pullback to the
affine points over `𝔸_{ℚ,∞}` is plot-smooth is smooth in every system of linear coordinates of
`ℝ ⊗_ℚ A`. -/
theorem isSmoothReal_of_isPlotSmooth_of_model [Nontrivial A] {𝔄 : Type*} [NormedRing 𝔄]
    [NormedAlgebra ℝ 𝔄] [CompleteSpace 𝔄] (e : ℝ ⊗[ℚ] A ≃ₐ[ℝ] 𝔄) {f : σ.Points ℝ → ℂ}
    (hf : (SchemeModel.groupScheme b σ).IsPlotSmooth (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ))
      (B := mixedEmbedding.mixedSpace ℚ)
      (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
      (fun x => f (σ.infiniteRealPoint b x))) :
    σ.IsSmoothReal f := by
  classical
  have : FiniteDimensional ℝ 𝔄 := LinearEquiv.finiteDimensional e.toLinearEquiv
  have : Nontrivial (ℝ ⊗[ℚ] A) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [Module.finrank_baseChange]; exact Module.finrank_pos)
  have : Nontrivial 𝔄 := e.toEquiv.symm.nontrivial
  -- a continuous linear functional with `ℓ 1 = 1`
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ (1 : 𝔄)
  have hg1 : g 1 = ‖(1 : 𝔄)‖ := by simpa using hg
  have hn1 : ‖(1 : 𝔄)‖ ≠ 0 := norm_ne_zero_iff.mpr one_ne_zero
  let ℓ : 𝔄 →L[ℝ] ℝ := ‖(1 : 𝔄)‖⁻¹ • g
  have hℓ : ℓ 1 = 1 := by
    change ‖(1 : 𝔄)‖⁻¹ • g 1 = 1
    rw [hg1, smul_eq_mul, inv_mul_cancel₀ hn1]
  -- the involution transported to the model
  let σR := σ.baseChange ℝ
  let τ : 𝔄 →L[ℝ] 𝔄 := LinearMap.toContinuousLinearMap
    (e.toLinearEquiv.toLinearMap ∘ₗ σR.linear ∘ₗ e.symm.toLinearEquiv.toLinearMap)
  have hτ (y : 𝔄) : τ y = e (σR (e.symm y)) := rfl
  have hτ1 : τ 1 = 1 := by rw [hτ, _root_.map_one, σR.apply_one, _root_.map_one]
  have hτmul (a a' : 𝔄) : τ (a * a') = τ a' * τ a := by
    rw [hτ, hτ, hτ, _root_.map_mul, σR.apply_mul, _root_.map_mul]
  have hτinv (a : 𝔄) : τ (τ a) = a := by
    rw [hτ, hτ, AlgEquiv.symm_apply_apply, σR.apply_apply, AlgEquiv.apply_symm_apply]
  have hsim (g : σ.Points ℝ) :
      e g.realElement * τ (e g.realElement) = algebraMap ℝ 𝔄 ((g.1.2 : ℝˣ) : ℝ) := by
    rw [hτ, AlgEquiv.symm_apply_apply, ← _root_.map_mul, ← AlgEquiv.commutes e]
    exact congrArg e ((σR.mem_similitudes_iff g.1).mp g.2)
  intro d c g₀
  obtain ⟨Ω𝔄, r, hΩo, hx₀Ω, hr, hrinv, hminv, hprop⟩ :=
    SimilitudeCalculus.exists_similitudeRetraction τ hτ1 hτmul hτinv ℓ hℓ
      ((g₀.1.1.isUnit).map e) (g₀.1.2.ne_zero) (hsim g₀)
  -- the real point attached to a model element of `Ω𝔄`
  let P : Ω𝔄 → σ.Points ℝ := fun y => σ.modelPoint e (r y) (hprop y y.2).1
    (ℓ (y * τ y)) (hprop y y.2).2.1 (hprop y y.2).2.2.1
  let G' : 𝔄 → ℂ := fun y => if hy : y ∈ Ω𝔄 then f (P ⟨y, hy⟩) else 0
  let Ψ : (Fin d → ℝ) →L[ℝ] 𝔄 := LinearMap.toContinuousLinearMap
    (e.toLinearEquiv.toLinearMap ∘ₗ c.symm.toLinearMap)
  have hΨ (z : Fin d → ℝ) : Ψ z = e (c.symm z) := rfl
  have hΨc (x : ℝ ⊗[ℚ] A) : Ψ (c x) = e x := by
    rw [hΨ, LinearEquiv.symm_apply_apply]
  refine ⟨Ψ ⁻¹' Ω𝔄, G' ∘ Ψ, hΩo.preimage Ψ.continuous, ?_, ?_, ?_⟩
  · change Ψ (c g₀.realElement) ∈ Ω𝔄
    rw [hΨc]
    exact hx₀Ω
  · -- smoothness, tested along plots through Euclidean balls
    intro z₀ hz₀
    apply ContDiffAt.contDiffWithinAt
    let W := EuclideanSpace ℝ (Fin d)
    let J : W ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
    have hUo : IsOpen ((fun w : W => Ψ (J w)) ⁻¹' Ω𝔄) :=
      hΩo.preimage (Ψ.continuous.comp J.continuous)
    have hw₀ : J.symm z₀ ∈ (fun w : W => Ψ (J w)) ⁻¹' Ω𝔄 := by
      change Ψ (J (J.symm z₀)) ∈ Ω𝔄
      rw [J.apply_symm_apply]
      exact hz₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUo _ hw₀
    let u := OpenPartialHomeomorph.univBall (J.symm z₀) ε
    have hut : u.target = Metric.ball (J.symm z₀) ε := OpenPartialHomeomorph.univBall_target _ hε
    let y : W → 𝔄 := fun w => Ψ (J (u w))
    have hy_mem (w : W) : y w ∈ Ω𝔄 := by
      have hw : w ∈ u.source := by
        rw [show u.source = univ from OpenPartialHomeomorph.univBall_source _ _]
        exact mem_univ w
      have hmem := u.map_source hw
      rw [hut] at hmem
      exact hball hmem
    have hy_smooth : ContDiff ℝ ∞ y :=
      Ψ.contDiff.comp (J.contDiff.comp OpenPartialHomeomorph.contDiff_univBall)
    -- the plot
    let p : W → (SchemeModel.groupScheme b σ).affinePoints
        (CommAlgCat.of ℚ (InfiniteAdeles ℚ)) := fun w =>
      (SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ (InfiniteAdeles ℚ))).symm
        (σ.pointsMap RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toAlgHom
          (P ⟨y w, hy_mem w⟩))
    -- coordinates of the plotted points
    have hvals (v : SimilitudeVariable κ) :
        ContDiff ℝ ∞ (fun w => σ.similitudeValues b (P ⟨y w, hy_mem w⟩) v) := by
      cases v with
      | unit i =>
        let L : 𝔄 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          (((Algebra.TensorProduct.basis ℝ b).coord i) ∘ₗ e.symm.toLinearEquiv.toLinearMap)
        have h := L.contDiff.comp (hr.comp_contDiff hy_smooth hy_mem)
        convert h using 1
        funext w
        rfl
      | unitInv i =>
        let L : 𝔄 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
          (((Algebra.TensorProduct.basis ℝ b).coord i) ∘ₗ e.symm.toLinearEquiv.toLinearMap)
        have h := L.contDiff.comp (hrinv.comp_contDiff hy_smooth hy_mem)
        convert h using 1
        funext w
        rfl
      | multiplier =>
        exact ℓ.contDiff.comp (hy_smooth.mul (τ.contDiff.comp hy_smooth))
      | multiplierInv =>
        exact hminv.comp_contDiff hy_smooth hy_mem
    have hpoly (P0 : MvPolynomial (SimilitudeVariable κ) ℚ) :
        ContDiff ℝ ∞ (fun w => aeval (fun v => σ.similitudeValues b (P ⟨y w, hy_mem w⟩) v) P0) := by
      induction P0 using MvPolynomial.induction_on with
      | C q =>
        simp only [aeval_C]
        exact contDiff_const
      | add p q hp hq =>
        simp only [_root_.map_add]
        exact hp.add hq
      | mul_X p v hp =>
        simp only [_root_.map_mul, aeval_X]
        exact hp.mul (hvals v)
    have hψc : Continuous (fun t : ℝ => InfiniteAdeleRing.ringEquiv_mixedSpace ℚ
        (RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv t)) :=
      (Langlands.Automorphic.CuspidalWhittaker.continuous_ringEquiv_mixedSpace ℚ).comp
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.continuous
    let ψ : ℝ →L[ℝ] mixedEmbedding.mixedSpace ℚ :=
      (((InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom.comp
        RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.toAlgEquiv.toRingHom
        ).toAddMonoidHom).toRealLinearMap hψc
    have hp : (SchemeModel.groupScheme b σ).CoordinateSmooth
        (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ)) (B := mixedEmbedding.mixedSpace ℚ)
        (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom 𝓘(ℝ, W) p := by
      intro a
      rw [contMDiff_iff_contDiff]
      obtain ⟨P0, hP0⟩ := Ideal.Quotient.mk_surjective
        ((Scheme.ΓSpecIso (CommRingCat.of (σ.similitudeCoordinateRing b))).hom a)
      have heval (w : W) :
          (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
            ((SchemeModel.groupScheme b σ).affinePointEvaluation
              (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ)) (p w) a) =
          ψ (aeval (fun v => σ.similitudeValues b (P ⟨y w, hy_mem w⟩) v) P0) := by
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
    have hG := hf W W p hp
    rw [contMDiff_iff_contDiff] at hG
    have hG' : ContDiff ℝ ∞ (fun w => G' (y w)) := by
      convert hG using 1
      funext w
      change G' (y w) = f (σ.infiniteRealPoint b (p w))
      rw [infiniteRealPoint_symm]
      exact dite_eq_left (hy_mem w)
    -- transfer back to a neighbourhood of `z₀`
    have hGu : ContDiffOn ℝ ∞ ((fun w => G' (y w)) ∘ u.symm) (Metric.ball (J.symm z₀) ε) :=
      hG'.comp_contDiffOn OpenPartialHomeomorph.contDiffOn_univBall_symm
    have heq : (fun w => G' (Ψ (J w))) =ᶠ[𝓝 (J.symm z₀)] ((fun w => G' (y w)) ∘ u.symm) := by
      filter_upwards [Metric.ball_mem_nhds (J.symm z₀) hε] with w hw
      rw [← hut] at hw
      change G' (Ψ (J w)) = G' (Ψ (J (u (u.symm w))))
      rw [u.right_inv hw]
    have hFJ : ContDiffAt ℝ ∞ (fun w => G' (Ψ (J w))) (J.symm z₀) :=
      (hGu.contDiffAt (Metric.ball_mem_nhds _ hε)).congr_of_eventuallyEq heq
    have h := hFJ.comp z₀ J.symm.contDiff.contDiffAt
    convert h using 1
    funext z
    change G' (Ψ z) = G' (Ψ (J (J.symm z)))
    rw [J.apply_symm_apply]
  · intro g hg
    have hg' : e g.realElement ∈ Ω𝔄 := by
      have h : Ψ (c g.realElement) ∈ Ω𝔄 := hg
      rwa [hΨc] at h
    change f g = G' (Ψ (c g.realElement))
    rw [hΨc]
    change f g = if hy : e g.realElement ∈ Ω𝔄 then f (P ⟨e g.realElement, hy⟩) else 0
    rw [dite_eq_left hg']
    congr 1
    symm
    apply modelPoint_eq
    · exact ((hprop _ hg').2.2.2 _ (hsim g)).symm
    · rw [hsim g, Algebra.algebraMap_eq_smul_one, ℓ.map_smul, hℓ, smul_eq_mul, mul_one]

/-- **Plot-smooth functions on the real similitude points are smooth.** For an involution `σ` of a
finite-dimensional nontrivial `ℚ`-algebra `A` with basis `b`, a function on `σ.Points ℝ` whose
pullback to the affine points of the similitude group scheme over `𝔸_{ℚ,∞}` is plot-smooth is
smooth in every system of linear coordinates of `ℝ ⊗_ℚ A`. -/
theorem isSmoothReal_of_isPlotSmooth [Nontrivial A] {f : σ.Points ℝ → ℂ}
    (hf : (SchemeModel.groupScheme b σ).IsPlotSmooth (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ))
      (B := mixedEmbedding.mixedSpace ℚ)
      (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
      (fun x => f (σ.infiniteRealPoint b x))) :
    σ.IsSmoothReal f := by
  classical
  -- the left regular representation on the coordinates in the basis `1 ⊗ b`
  let L : ℝ ⊗[ℚ] A →ₐ[ℝ] ((κ → ℝ) →L[ℝ] (κ → ℝ)) :=
    ((Module.End.toContinuousLinearMap (κ → ℝ)).toAlgHom.comp
      (Matrix.toLinAlgEquiv' (R := ℝ) (n := κ)).toAlgHom).comp
      (Algebra.leftMulMatrix (Algebra.TensorProduct.basis ℝ b))
  have hL : Function.Injective L :=
    ((Module.End.toContinuousLinearMap (κ → ℝ)).injective.comp
      (Matrix.toLinAlgEquiv' (R := ℝ) (n := κ)).injective).comp
      (Algebra.leftMulMatrix_injective (Algebra.TensorProduct.basis ℝ b))
  let e := AlgEquiv.ofInjective L hL
  have hclosed : IsClosed (L.range : Set ((κ → ℝ) →L[ℝ] (κ → ℝ))) :=
    Submodule.closed_of_finiteDimensional (Subalgebra.toSubmodule L.range)
  have : CompleteSpace L.range := hclosed.completeSpace_coe
  exact σ.isSmoothReal_of_isPlotSmooth_of_model b (𝔄 := L.range) e hf

end Smooth

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

/-- **Plot-smooth functions on `GG(ℝ)` are smooth.** A function on the real points of the Harris
similitude group whose pullback to the points over the rational infinite adeles is plot-smooth is
smooth in linear coordinates of `ℝ ⊗_ℚ A`. -/
theorem isSmoothReal_of_isPlotSmooth {f : D.rationalInvolution.Points ℝ → ℂ}
    (hf : D.rationalGroupScheme.IsPlotSmooth (CommAlgCat.of ℚ (InfiniteAdeleRing ℚ))
      (B := mixedEmbedding.mixedSpace ℚ)
      (InfiniteAdeleRing.ringEquiv_mixedSpace ℚ).toRingHom
      (fun x => f (D.infiniteAdelicPointsContinuousEquiv x))) :
    D.rationalInvolution.IsSmoothReal f := by
  have := D.finite_rat
  have : IsSimpleRing A := D.simple
  exact D.rationalInvolution.isSmoothReal_of_isPlotSmooth D.rationalBasis hf

end Langlands.Shimura.CentralSimpleUnitaryData
