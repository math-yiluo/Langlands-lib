import Langlands.Analysis.FiniteFunctionFlow
import Langlands.Automorphic.GroupSchemeCentralCurveAction
import Langlands.Automorphic.GroupSchemeLeviCenterRestrictionProof
import Langlands.Automorphic.GroupSchemeActualDifferential
import Langlands.Covering.CentralCoverSmoothRightTranslation

/-! # The finite Levi center orbit and lifted central flows -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter NumberField
open scoped Classical CategoryTheory.MonObj ContDiff Manifold TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Geometry.Manifold

section Orbit

variable {F : Type u} [Field F] [NumberField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
  {d m : ℕ} {hG : SmoothOfRelativeDimension d G.X.hom}
  (hM : SmoothOfRelativeDimension m M.X.hom)
  (hcG : AdelicDifferentialCommutator F G hG) (j : M ⟶ G)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}
  (hπ : IsFiniteCentralCovering π) (hφ : IsSmoothFunction π φ)

local notation "A∞" => CommAlgCat.of F (InfiniteAdeleRing F)
local notation "coords" => RingEquiv.toRingHom (InfiniteAdeleRing.ringEquiv_mixedSpace F)
local notation "J" => pointEnvelopingMap F hM hG j
local notation "Z" => AdelicEnvelopingCenter F M hM

/-- Evaluate each Levi central operator on all left increments of a smooth
covering function, using its right translate at the identity. -/
def coverLeviCenterOrbit : Z →ₗ[ℂ] (E → ℂ) where
  toFun z b := coverEnvelopingValue hcG (hφ.rightTranslate hπ b) (J z.val) 1
  map_add' z z' := by
    funext b
    change coverEnvelopingValue hcG (hφ.rightTranslate hπ b) (J (z.val + z'.val)) 1 = _
    unfold coverEnvelopingValue
    rw [map_add, map_add, LinearMap.add_apply]
    rfl
  map_smul' t z := by
    funext b
    change coverEnvelopingValue hcG (hφ.rightTranslate hπ b) (J (t • z.val)) 1 = _
    unfold coverEnvelopingValue
    rw [map_smul, map_smul, LinearMap.smul_apply]
    rfl

@[simp]
theorem coverLeviCenterOrbit_apply_one (b : E) :
    coverLeviCenterOrbit hM hcG j hπ hφ 1 b = φ b := by
  let hb := hφ.rightTranslate hπ b
  obtain ⟨h, hh⟩ := hb.2.1 (1 : E)
  change coverEnvelopingValue hcG hb (J 1) 1 = _
  rw [map_one, coverEnvelopingValue_of_slice hcG hπ hb 1 hh, map_one, Module.End.one_apply]
  simpa only [one_mul] using (hh.self_of_nhds 1 (by simp only [map_one])).symm

private theorem coverLeviCenterOrbit_of_slice (z : Z) (b : E)
    {h : InfinitePlotSmoothFunctions F G}
    (hh : IsArchimedeanSlice π (fun e => φ (e * b)) 1 h.val) :
    coverLeviCenterOrbit hM hcG j hπ hφ z b =
      (plotSmoothCenterAction F M hM (adelicDifferentialCommutator_of_smooth F M hM) z
        (plotSmoothPullback j h)).val 1 := by
  let hcM := adelicDifferentialCommutator_of_smooth F M hM
  change coverEnvelopingValue hcG (hφ.rightTranslate hπ b) (J z.val) 1 = _
  rw [coverEnvelopingValue_of_slice hcG hπ (hφ.rightTranslate hπ b) (J z.val) hh]
  have hPull := congrArg (fun f : InfinitePlotSmoothFunctions F M => f.val 1)
    (pointPullback_envelopingAction hM hG hcM hcG j z.val h)
  change (plotSmoothEnvelopingAction F G hG hcG (J z.val) h).val (M.affinePointsTarget j A∞ 1) =
    (plotSmoothCenterAction F M hM hcM z (plotSmoothPullback j h)).val 1 at hPull
  rw [map_one] at hPull
  exact hPull

private theorem coverLeviCenterOrbit_curve_derivative (hMr : IsConnectedReductive M) :
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F M hM
    ∀ (curve : ℝ → InfiniteAdelicGroupPoints F M),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F m) ∞ curve →
      curve 0 = 1 → (∀ t u, curve (t + u) = curve t * curve u) → (∀ t a, Commute (curve t) a) →
    ∀ s : ℝ → E, Continuous s → s 0 = 1 → (∀ t u, s (t + u) = s t * s u) →
      (∀ t, π (s t) = ofInfinite F G (M.affinePointsTarget j A∞ (curve t))) →
    ∃ w : Z, ∀ (z : Z) (b : E) (t : ℝ),
      HasDerivAt (fun u => coverLeviCenterOrbit hM hcG j hπ hφ z (s u * b))
        (coverLeviCenterOrbit hM hcG j hπ hφ (w * z) (s t * b)) t := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F M hM
  let := smoothLieGroup F M hM
  let : LieGroup 𝓘(ℝ, smoothModel F m) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F M) := LieGroup.of_le (n := ∞) (by simp)
  dsimp only
  intro curve hγ hγ0 hγadd hγc s hs hs0 hsAdd hsπ
  let X := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F m) curve 0 (1 : ℝ)
  let w : Z := ⟨UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X),
    centralCurveEnveloping F M hM hMr curve hγ hγ0 hγc⟩
  let Ψ := coverLeviCenterOrbit hM hcG j hπ hφ
  let hcM := adelicDifferentialCommutator_of_smooth F M hM
  refine ⟨w, fun z b t => ?_⟩
  let b₀ := s t * b
  have hφt := hφ.rightTranslate hπ b₀
  obtain ⟨h, hh⟩ := hφt.2.1 (1 : E)
  obtain ⟨L, hL, hFixed⟩ := hφt.2.2
  let U := {y : E | φ (y * b₀) = h.val (infinite F G (π y))}
  have hU : U ∈ 𝓝 (1 : E) := by
    change ∀ᶠ y in 𝓝 (1 : E), φ (y * b₀) = h.val (infinite F G (π y))
    simpa only [one_mul] using hh.eventually_apply_infinite hπ hL hFixed
  obtain ⟨W, hWU, hWo, hW1⟩ := mem_nhds_iff.mp hU
  let f := plotSmoothPullback j h
  let g := plotSmoothCenterAction F M hM hcM z f
  have hShift : (fun u => Ψ z (s (u + t) * b)) =ᶠ[𝓝 0] fun u => g.val (curve u) := by
    have hst : Tendsto s (𝓝 0) (𝓝 1) := hs.tendsto' 0 1 hs0
    filter_upwards [hst (hWo.mem_nhds hW1)] with u hu
    let a := M.affinePointsTarget j A∞ (curve u)
    let H := G.plotSmoothRightAction A∞ coords a h
    have hnear : Tendsto (fun y : E => y * s u) (𝓝 1) (𝓝 (s u)) :=
      (continuous_id.mul continuous_const).tendsto' 1 (s u) (one_mul (s u))
    have hslice : IsArchimedeanSlice π (fun x => φ (x * (s (u + t) * b))) 1 H.val :=
      IsArchimedeanSlice.of_eventually_apply_infinite (by
        filter_upwards [hnear (hWo.mem_nhds hu)] with y hy
        have he : φ ((y * s u) * b₀) = h.val (infinite F G (π (y * s u))) := hWU hy
        simpa only [b₀, hsAdd, mul_assoc, map_mul, hsπ, infinite_ofInfinite, a, H, one_mul,
          plotSmoothRightAction_apply] using he)
    have hComp : plotSmoothPullback j H = M.plotSmoothRightAction A∞ coords (curve u) f := by
      apply Subtype.ext
      funext x
      simp only [H, f, a, plotSmoothPullback_apply, plotSmoothRightAction_apply, map_mul]
    rw [coverLeviCenterOrbit_of_slice hM hcG j hπ hφ z _ hslice, hComp,
      ← plotSmoothCenterAction_rightTranslation F M hM hcM hMr (curve u) z f,
      plotSmoothRightAction_apply, one_mul]
  have hSmooth : ContMDiff 𝓘(ℝ, smoothModel F m) 𝓘(ℝ, ℂ) ∞ g.val :=
    (isPlotSmooth_iff_contMDiff F M hM _).mp g.property
  have hDer := hasDerivAt_mul_smoothOneParameter curve hγ hγ0 hγadd g.val hSmooth 1 0
  simp only [one_mul, hγ0] at hDer
  have hRhs : groupDirectionalValue 𝓘(ℝ, smoothModel F m) X g.val 1 = Ψ (w * z) b₀ := by
    rw [coverLeviCenterOrbit_of_slice hM hcG j hπ hφ (w * z) b₀ hh]
    change (plotSmoothDifferential F M hM X g).val 1 =
      (plotSmoothEnvelopingAction F M hM hcM (w.val * z.val) f).val 1
    rw [map_mul, Module.End.mul_apply]
    rw [show (plotSmoothEnvelopingAction F M hM hcM w.val) =
      plotSmoothDifferential F M hM X from
      plotSmoothEnvelopingAction_real_generator F M hM hcM X]
    rfl
  change HasDerivAt (fun u => g.val (curve u))
    (groupDirectionalValue 𝓘(ℝ, smoothModel F m) X g.val 1) 0 at hDer
  rw [hRhs] at hDer
  have hDer0 := hDer.congr_of_eventuallyEq hShift
  have hDerT := hDer0.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  rw [one_smul] at hDerT
  simpa only [Function.comp_def, id_eq, sub_add_cancel, b₀] using hDerT

end Orbit

/-- A cofinite Levi annihilator gives a finite-dimensional orbit under Levi
central operators. The orbit is preserved by left translations along each
lifted smooth central one-parameter subgroup of the Levi. -/
def CoverLeviCenterOrbitStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G M : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] [IsAffine M.X.left]
    (j : M ⟶ G) (d m : ℕ) (hG : SmoothOfRelativeDimension d G.X.hom)
    (hM : SmoothOfRelativeDimension m M.X.hom) (hcG : AdelicDifferentialCommutator F G hG),
    IsConnectedReductive M →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (hπ : IsFiniteCentralCovering π)
    (φ : E → ℂ) (hφ : IsSmoothFunction π φ)
    (I : Ideal (AdelicEnvelopingCenter F M hM)),
    Module.Finite ℂ (AdelicEnvelopingCenter F M hM ⧸ I.restrictScalars ℂ) →
    (∀ z ∈ I, coverLeviCenterOrbit hM hcG j hπ hφ z = 0) →
    let P := LinearMap.range (coverLeviCenterOrbit hM hcG j hπ hφ)
    FiniteDimensional ℂ P ∧
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F M hM
    ∀ (curve : ℝ → InfiniteAdelicGroupPoints F M),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F m) ∞ curve →
      curve 0 = 1 → (∀ t u, curve (t + u) = curve t * curve u) → (∀ t a, Commute (curve t) a) →
    ∀ s : ℝ → E, Continuous s → s 0 = 1 → (∀ t u, s (t + u) = s t * s u) →
      (∀ t, π (s t) = ofInfinite F G (M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) (curve t))) →
    ∀ (g : P) (t : ℝ), (fun b => g.val (s t * b)) ∈ P

set_option maxHeartbeats 800000 in
theorem coverLeviCenterOrbit_finite : CoverLeviCenterOrbitStatement.{u, v} := by
  intro F _ _ G M _ _ j d m hG hM hcG hMr E _ _ _ π hπ φ hφ I hI hAnn P
  let Ψ := coverLeviCenterOrbit hM hcG j hπ hφ
  let Z := AdelicEnvelopingCenter F M hM
  let : Module.Finite ℂ (Z ⧸ I.restrictScalars ℂ) := hI
  let q := (I.restrictScalars ℂ).liftQ Ψ.rangeRestrict
    (fun z hz => Subtype.ext (hAnn z hz))
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨z, hz⟩ := x.property
    exact ⟨Submodule.Quotient.mk z, Subtype.ext hz⟩
  let : Module.Finite ℂ P := Module.Finite.of_surjective q hq
  refine ⟨‹Module.Finite ℂ P›, ?_⟩
  dsimp only
  intro curve hγ hγ0 hγadd hγc s hs hs0 hsAdd hsπ g t
  obtain ⟨w, hd⟩ := coverLeviCenterOrbit_curve_derivative hM hcG j hπ hφ hMr
    curve hγ hγ0 hγadd hγc s hs hs0 hsAdd hsπ
  let A := LinearMap.mulLeft ℂ w
  let c (b : E) (u : ℝ) := s u * b
  have hc0 (b : E) : c b 0 = b := by simp only [c, hs0, one_mul]
  have hker : LinearMap.ker Ψ ≤ (LinearMap.ker Ψ).comap A := by
    intro z hz
    change Ψ (w * z) = 0
    change Ψ z = 0 at hz
    funext b
    have h := hd z b 0
    change HasDerivAt (fun u => Ψ z (c b u)) (Ψ (w * z) (c b 0)) 0 at h
    rw [hz, hc0] at h
    exact h.unique (hasDerivAt_const 0 (0 : ℂ))
  let A₀ := (LinearMap.ker Ψ).mapQ (LinearMap.ker Ψ) A hker
  let e := Ψ.quotKerEquivRange
  let D : Module.End ℂ P := e.toLinearMap ∘ₗ A₀ ∘ₗ e.symm.toLinearMap
  have hD (b : E) (u : ℝ) (f : P) :
      HasDerivAt (fun v => f.val (c b v)) ((D f).val (c b u)) u := by
    obtain ⟨z, hz⟩ := f.property
    have he : e (Submodule.Quotient.mk z) = f := Subtype.ext hz
    rw [← he]
    have hDz : (D (e (Submodule.Quotient.mk z))).val = Ψ (w * z) := by
      change (e (A₀ (e.symm (e (Submodule.Quotient.mk z))))).val = _
      rw [LinearEquiv.symm_apply_apply, Submodule.mapQ_apply]
      exact Ψ.quotKerEquivRange_apply_mk _
    rw [hDz]
    exact hd z b u
  exact Langlands.Analysis.function_comp_flow_mem P (Module.finBasis ℂ P) D c hc0 hD g t

end Langlands.Covering.CentralCover
