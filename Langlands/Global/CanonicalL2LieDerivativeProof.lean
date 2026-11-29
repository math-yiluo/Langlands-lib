import Langlands.Global.CanonicalL2LieDerivativeStatement
import Langlands.Automorphic.GroupSchemeManifoldSmooth
import Langlands.Geometry.Manifold.LieGroupIntegrationByParts
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Compatibility of real Lie derivatives with canonical quotient representatives -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Global

open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Geometry.Manifold Langlands.GroupScheme
  AdelicGroupPoints InfiniteAdelicGroupPoints RestrictionSplitCentre

/-- The positive right-orbit difference quotients identify the Hilbert Lie derivative
with the pointwise invariant derivative of the smooth slices. -/
theorem canonicalL2LieDerivative : CanonicalL2LieDerivativeStatement := by
  classical
  intro F _ _ G _ _ hG d hsmooth
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  dsimp only
  intro w φ hw hφi hφs hφae X
  let H := InfiniteAdelicGroupPoints F G
  let I := 𝓘(ℝ, smoothModel F d)
  let : IsManifold I ∞ H := smoothIsManifold F G hsmooth
  let : LieGroup I (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  let Γ := canonicalRationalSubgroup F G
  let Q := CanonicalQuotient F G
  let dq := canonicalMeasure F G
  let R := (canonicalL2BoundedRightAction hG).comp (ofInfinite F G).toMonoidHom
  let D : Lp ℂ 2 dq := lieDerivative I R X w
  let v : (x : H) → TangentSpace I x := mulInvariantVectorField X
  have hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I H)) :=
    (contMDiff_mulInvariantVectorField X).of_le (by simp)
  obtain ⟨curve, hc0, hc⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (x₀ := (1 : H)) hv.contMDiffAt
  have hcDeriv : HasMFDerivAt 𝓘(ℝ, ℝ) I curve 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (curve 0))) :=
    hc.hasMFDerivAt
  let orbit : ℝ → Lp ℂ 2 dq := fun t => R (curve t) w
  have hOrbitDeriv : HasDerivAt orbit D 0 := by
    have hw' : MDifferentiableAt I 𝓘(ℝ, Lp ℂ 2 dq) (orbitMap R w) 1 :=
      hw.mdifferentiableAt (by simp)
    rw [← hc0] at hw'
    have hd := (hw'.hasMFDerivAt.comp (0 : ℝ) hcDeriv).hasFDerivAt.hasDerivAt
    let velocity : H → Lp ℂ 2 dq := fun x =>
      mfderiv I 𝓘(ℝ, Lp ℂ 2 dq) (orbitMap R w) x (mulInvariantVectorField X x)
    have hd' : HasDerivAt orbit (velocity (curve 0)) 0 := by
      change HasDerivAt orbit
        (mfderiv I 𝓘(ℝ, Lp ℂ 2 dq) (orbitMap R w) (curve 0)
          (((1 : ℝ →L[ℝ] ℝ).smulRight (mulInvariantVectorField X (curve 0))) 1)) 0 at hd
      simpa only [velocity, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
        using hd
    have hId : (fun x : H => (1 : H) * x) = id := funext one_mul
    have hX : mulInvariantVectorField X (1 : H) = X :=
      congrArg (fun L : smoothModel F d →L[ℝ] smoothModel F d => L X)
        ((mfderiv_congr (I := I) (I' := I) (x := (1 : H)) hId).trans (mfderiv_id (I := I)))
    have hVelocity : velocity 1 = D :=
      congrArg (fun Y : TangentSpace I (1 : H) =>
        mfderiv I 𝓘(ℝ, Lp ℂ 2 dq) (orbitMap R w) 1 Y) hX
    rwa [hc0, hVelocity] at hd'
  let value : Q → ℝ → ℂ := fun q t => φ (q.out * ofInfinite F G (curve t))
  let deriv : Q → ℂ := fun q => groupDirectionalValue I X
    (functionInfiniteSlice F G φ (finite F G q.out)) (infinite F G q.out)
  have hValueDeriv (q : Q) : HasDerivAt (value q) (deriv q) 0 := by
    let a := infinite F G q.out
    let b := finite F G q.out
    let slice := functionInfiniteSlice F G φ b
    have hslice : ContMDiff I 𝓘(ℝ, ℂ) ∞ slice :=
      (isPlotSmooth_iff_contMDiff F G hsmooth slice).mp (hφs b)
    have heq : value q = fun t => slice (a * curve t) := by
      funext t
      change φ (q.out * ofInfinite F G (curve t)) = φ (pair F G (a * curve t) b)
      conv_lhs => rw [ofInfinite_eq_pair, ← pair_projections F G q.out, pair_mul, mul_one]
    rw [heq]
    simpa only [deriv, a, b, slice, hc0, mul_one] using
      hasDerivAt_mul_curve X hslice a hcDeriv
  -- Descend the representative and pull its almost-everywhere equality back by right translation.
  let lifted := LeftCosetSpace.lift Γ φ (fun r => hφi r r.property)
  have hLift (q : Q) : lifted q = φ q.out :=
    (congrArg lifted (Quotient.out_eq q).symm).trans (LeftCosetSpace.lift_mk Γ φ _ _)
  have hRep : (w : Q → ℂ) =ᵐ[dq] lifted := hφae.trans (ae_of_all _ fun q => (hLift q).symm)
  let hInv := canonicalMeasure_rightInvariant F G centralSplitTorusCharacter hG
  have hOrbitAE (t : ℝ) : (orbit t : Q → ℂ) =ᵐ[dq] fun q => value q t := by
    let g := ofInfinite F G (curve t)
    have hPull : (orbit t : Q → ℂ) =ᵐ[dq] fun q => w (LeftCosetSpace.rightTranslate Γ g q) :=
      coeFn_rationalQuotientL2RightTranslate F G dq hInv g w
    refine hPull.trans (((hInv g).quasiMeasurePreserving.ae_eq_comp hRep).trans ?_)
    refine ae_of_all _ fun q => ?_
    change lifted (LeftCosetSpace.rightTranslate Γ g q) = φ (q.out * g)
    have hq : LeftCosetSpace.mk Γ q.out = q := Quotient.out_eq q
    calc
      lifted (LeftCosetSpace.rightTranslate Γ g q) =
          lifted (LeftCosetSpace.rightTranslate Γ g (LeftCosetSpace.mk Γ q.out)) :=
        congrArg (fun z => lifted (LeftCosetSpace.rightTranslate Γ g z)) hq.symm
      _ = φ (q.out * g) := by
        rw [LeftCosetSpace.rightTranslate_mk]
        exact LeftCosetSpace.lift_mk Γ φ _ _
  have hSlope (t : ℝ) : (slope orbit 0 t : Q → ℂ) =ᵐ[dq] fun q => slope (value q) 0 t := by
    simp only [slope_def_module, sub_zero]
    filter_upwards [Lp.coeFn_smul (t⁻¹ : ℝ) (orbit t - orbit 0),
      Lp.coeFn_sub (orbit t) (orbit 0), hOrbitAE t, hOrbitAE 0] with q hs hsub ht hzero
    simp only [Pi.smul_apply, Pi.sub_apply] at hs hsub
    rw [hs, hsub, ht, hzero]
  -- Use one sequence to compare the two limits on a common conull set.
  obtain ⟨ts, hts, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hOrbitDeriv.tendsto_slope).exists_seq_tendsto_ae'
  have hSlopes : ∀ᵐ q ∂dq, ∀ n, (slope orbit 0 (ts n) : Q → ℂ) q = slope (value q) 0 (ts n) :=
    ae_all_iff.mpr (fun n => hSlope (ts n))
  filter_upwards [hlim, hSlopes] with q hq hsq
  have hq' := ((hValueDeriv q).tendsto_slope.comp hts).congr
    (fun n => (hsq n).symm)
  exact tendsto_nhds_unique hq hq'

end Langlands.Global
