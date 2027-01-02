import Langlands.Stabilization.Spectral.InducedFormSmooth
import Langlands.Global.AdelicSmoothReproducingKernel
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.AdelicHilbertReproduction
import Langlands.Analysis.L2BochnerRepresentative
import Langlands.Representation.Archimedean.GardingDensity
import Langlands.Global.AdelicRightConvolutionEnveloping
import Langlands.Geometry.Manifold.LieGroupIntegrationByParts
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Smooth reproduction and differentiation of induced vectors -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.Analysis

namespace Langlands.Stabilization.Spectral

section Reproduction

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)
    {ρ : Representation ℂ (AdelicGroupPoints F G) X.Space} (hρ : X.IsRightAction ρ)

local notation "H" => InfiniteAdelicGroupPoints F G
local notation "A" => AdelicGroupPoints F G
local notation "Q" => D.K × RationalQuotient F M
local notation "res" => inducedRestriction D.K X.p X.l
local notation "ι∞" => ofInfinite F G

/-- Transport one archimedean reproducing kernel through the weighted restriction. -/
private theorem induced_reproduced {φ : A → ℂ} {x : X.Space} (hφ : X.IsForm φ)
    (hx : X.Represents x φ) (κ : H → ℂ) (hc : Continuous κ) (hs : HasCompactSupport κ)
    (hrep : ∀ g : A, φ g = ∫ a, φ (g * ι∞ a) * κ a ∂(Measure.haar : Measure H)) :
    (∫ a, κ a • archimedeanAction ρ hρ.norm (ι∞).toMonoidHom a x
      ∂(Measure.haar : Measure H)) = x := by
  let := LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure
    (rationalSubgroup F M) (isDiscrete_rationalSubgroup F M) X.μM
  have : SigmaFinite X.measure := by unfold InducingParabolic.measure inducedL2Measure; infer_instance
  let u (a : H) := archimedeanAction ρ hρ.norm (ι∞).toMonoidHom a x
  have cu : Continuous u := (hρ.continuous x).comp (ι∞).continuous
  let J : X.Space →L[ℂ] Lp ℂ 2 X.measure := Submodule.subtypeL _
  let f (z : H × D.K) (m : AdelicGroupPoints F M) :=
    κ z.1 * φ (AdelicGroupPoints.map F X.P G X.p
      (AdelicGroupPoints.map F M X.P X.l m) * (z.2.val * ι∞ z.1))
  have cf : Continuous (fun z : (H × D.K) × AdelicGroupPoints F M => f z.1 z.2) := by
    have ck : Continuous (fun z : (H × D.K) × AdelicGroupPoints F M => z.1.2.val) :=
      continuous_subtype_val.comp continuous_fst.snd
    exact (hc.comp continuous_fst.fst).mul (hφ.1.2.1.1.comp
      (((AdelicGroupPoints.map F X.P G X.p).continuous.comp
        ((AdelicGroupPoints.map F M X.P X.l).continuous.comp continuous_snd)).mul
        (ck.mul ((ι∞).continuous.comp continuous_fst.fst))))
  have cm := LeftCosetSpace.continuous_out_of_invariant (rationalSubgroup F M) f cf
    (fun z _ hd m => congrArg (κ z.1 * ·)
      (InducedInnerProductIntegrable.form_rational_mul hφ.1.1 hd m (z.2.val * ι∞ z.1)))
  let r (z : H × Q) := κ z.1 * res (fun g => φ (g * ι∞ z.1)) z.2
  have cr : Continuous r := by
    simpa only [Function.comp_def, r, f, inducedRestriction, mul_assoc] using
      cm.comp (show Continuous (fun z : H × Q => ((z.1, z.2.1), z.2.2)) by fun_prop)
  have hi : Integrable (fun a => κ a • u a) (Measure.haar : Measure H) :=
    (hc.smul cu).integrable_of_hasCompactSupport (hs.smul_right (f' := u))
  apply Subtype.ext
  apply Lp.ext
  change ⇑(J (∫ a, κ a • u a ∂(Measure.haar : Measure H))) =ᵐ[X.measure] ⇑(J x)
  rw [← J.integral_comp_comm hi]
  refine EventuallyEq.trans ?_ hx.symm
  have he : (fun q : Q => ∫ a, r (a,q) ∂(Measure.haar : Measure H)) = res φ := by
    funext q
    let g := AdelicGroupPoints.map F X.P G X.p
      (AdelicGroupPoints.map F M X.P X.l q.2.out) * q.1.val
    change (∫ a, κ a * φ (g * ι∞ a) ∂(Measure.haar : Measure H)) = φ g
    rw [hrep g]
    exact integral_congr_ae (Eventually.of_forall fun a => mul_comm (κ a) (φ (g * ι∞ a)))
  rw [← he]
  refine coeFn_integral_l2_ae_eq (f := r) (J.integrable_comp hi) cr.aestronglyMeasurable ?_
  refine Eventually.of_forall fun a => ?_
  change ⇑(J (κ a • u a)) =ᵐ[X.measure] _
  rw [map_smul]
  have ht : ⇑(J (u a)) =ᵐ[X.measure] res (fun g => φ (g * ι∞ a)) := hρ.translate hφ hx (ι∞ a)
  exact (Lp.coeFn_smul (κ a) (J (u a))).trans (ht.const_smul (κ a))

end Reproduction

/-- Differentiation of an orbit after a fixed bounded map into an `L²` space.
The representative at each point of the measure space can have a different
base point and a different smooth function. -/
private theorem orbit_derivative_ae
    {E L V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace L] [ChartedSpace E L] [Group L] [LieGroup 𝓘(ℝ, E) ∞ L]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace T] {μ₀ : Measure T}
    (σ : L →* (V →L[ℂ] V)) (J : V →L[ℂ] Lp ℂ 2 μ₀)
    {w : V} (hw : Langlands.Archimedean.IsSmoothVector 𝓘(ℝ, E) σ w)
    (b : T → L) (f : T → L → ℂ) (hf : ∀ q, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (f q))
    (h : ∀ a, ⇑(J (σ a w)) =ᵐ[μ₀] fun q => f q (b q * a)) (Y : E) :
    ⇑(J (lieDerivative 𝓘(ℝ, E) σ Y w)) =ᵐ[μ₀]
      fun q => groupDirectionalValue 𝓘(ℝ, E) Y (f q) (b q) := by
  let I := 𝓘(ℝ, E)
  let : LieGroup I (minSmoothness ℝ 3) L := LieGroup.of_le (n := ∞) (by simp)
  let v : (x : L) → TangentSpace I x := mulInvariantVectorField (G := L) (I := I) Y
  have hv : ContMDiff I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I L)) :=
    (contMDiff_mulInvariantVectorField (I := I) (G := L) Y).of_le (by simp)
  obtain ⟨c, hc0, hc⟩ :=
    exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 (x₀ := (1 : L)) hv.contMDiffAt
  have hc' : HasMFDerivAt 𝓘(ℝ, ℝ) I c 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (v (c 0))) :=
    hc.hasMFDerivAt
  have hder : HasDerivAt (fun t => σ (c t) w) (lieDerivative I σ Y w) 0 := by
    have hw' : MDifferentiableAt I 𝓘(ℝ, V) (orbitMap σ w) 1 :=
      hw.mdifferentiableAt (by simp)
    rw [← hc0] at hw'
    have hd := (hw'.hasMFDerivAt.comp (0 : ℝ) hc').hasFDerivAt.hasDerivAt
    let velocity (x : L) := mfderiv I 𝓘(ℝ, V) (orbitMap σ w) x (v x)
    have hd' : HasDerivAt (fun t => σ (c t) w) (velocity (c 0)) 0 := by
      change HasDerivAt (fun t => σ (c t) w)
        (mfderiv I 𝓘(ℝ, V) (orbitMap σ w) (c 0)
          (((1 : ℝ →L[ℝ] ℝ).smulRight (v (c 0))) 1)) 0 at hd
      simpa only [velocity, ContinuousLinearMap.smulRight_apply, one_apply_eq_self, one_smul]
        using hd
    have hId : (fun x : L => (1 : L) * x) = id := funext one_mul
    have hY : v 1 = Y :=
      congrArg (fun R : E →L[ℝ] E => R Y)
        ((mfderiv_congr (I := I) (I' := I) (x := (1 : L)) hId).trans (mfderiv_id (I := I)))
    have hVelocity : velocity 1 = lieDerivative I σ Y w :=
      congrArg (fun Z : TangentSpace I (1 : L) => mfderiv I 𝓘(ℝ, V) (orbitMap σ w) 1 Z) hY
    rwa [hc0, hVelocity] at hd'
  let orbit (t : ℝ) := J (σ (c t) w)
  have horbit : HasDerivAt orbit (J (lieDerivative I σ Y w)) 0 :=
    (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hder
  let value (q : T) (t : ℝ) := f q (b q * c t)
  have hvalue (q : T) : HasDerivAt (value q) (groupDirectionalValue I Y (f q) (b q)) 0 := by
    simpa only [value, hc0, mul_one] using hasDerivAt_mul_curve Y (hf q) (b q) hc'
  have hslope (t : ℝ) : ⇑(slope orbit 0 t) =ᵐ[μ₀] fun q => slope (value q) 0 t := by
    simp only [slope_def_module, sub_zero]
    have hae (r : ℝ) : ⇑(orbit r) =ᵐ[μ₀] fun q => value q r := h (c r)
    filter_upwards [Lp.coeFn_smul (t⁻¹ : ℝ) (orbit t - orbit 0),
      Lp.coeFn_sub (orbit t) (orbit 0), hae t, hae 0] with q hs hsub ht hzero
    simp only [Pi.smul_apply, Pi.sub_apply] at hs hsub
    rw [hs, hsub, ht, hzero]
  obtain ⟨ts, hts, hlim⟩ :=
    (tendstoInMeasure_of_tendsto_Lp horbit.tendsto_slope).exists_seq_tendsto_ae'
  have hs : ∀ᵐ q ∂μ₀, ∀ n, (slope orbit 0 (ts n) : T → ℂ) q = slope (value q) 0 (ts n) :=
    ae_all_iff.mpr (fun n => hslope (ts n))
  filter_upwards [hlim, hs] with q hq he
  exact tendsto_nhds_unique hq (((hvalue q).tendsto_slope.comp hts).congr
    (fun n => (he n).symm))

/-- Reproduction makes each inducing form smooth. Differentiating the full
family of its translates then gives the enveloping action on the slices. -/
theorem inducedFormSmooth : InducedFormSmoothStatement := by
  classical
  intro F _ _ G _ _ _ D M _ _ X ρ hρ φ x hφ hx
  let H := InfiniteAdelicGroupPoints F G
  let A := AdelicGroupPoints F G
  let Q := D.K × RationalQuotient F M
  let arch := ofInfinite F G
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G D.hsmooth
  let := smoothLieGroup F G D.hsmooth
  let I := 𝓘(ℝ, smoothModel F D.d)
  let : LieGroup I (minSmoothness ℝ 3) H := LieGroup.of_le (n := ∞) (by simp)
  let σ := archimedeanAction ρ hρ.norm arch.toMonoidHom
  have hx' : Langlands.Archimedean.IsSmoothVector I σ x := by
    obtain ⟨κ, hκ, hc, he⟩ := exists_smoothInfiniteReproducer F G D.hG D.rho D.hrho D.hsmooth
      (D.K.comap arch.toMonoidHom) D.hmax.isMaximalCompact_comap_ofInfinite φ
      hφ.1.2.1.2.1 hφ.1.2.2.1 hφ.1.2.2.2.1
    have hk := (isPlotSmooth_iff_contMDiff F G D.hsmooth κ).mp hκ
    have hσ : IsContinuousRepresentation σ :=
      continuous_action_of_isometric_orbits σ (fun a v => hρ.norm (arch a) v)
        (fun v => (hρ.continuous v).comp arch.continuous)
    have hrep : (∫ a, κ a • σ a x ∂(Measure.haar : Measure H)) = x :=
      induced_reproduced X hρ hφ hx κ hk.continuous hc he
    rw [← hrep]
    exact isSmoothVector_gardingIntegral (Measure.haar : Measure H) σ hσ κ hk hc x
  let V := Langlands.Archimedean.smoothVectors I σ
  let w : V := ⟨x, hx'⟩
  refine ⟨w, rfl, ?_⟩
  let S := FiniteAdelicGroupPoints F G → InfinitePlotSmoothFunctions F G
  let f : S := fun b => ⟨functionInfiniteSlice F G φ b, hφ.1.2.1.2.1 b⟩
  let value (s : S) (g : A) := (s (finite F G g)).val (infinite F G g)
  let R (v : X.Space) (s : S) :=
    ∀ y : A, X.Represents (ρ y v) (fun g => value s (g * y))
  have hinit : R w.val f := by
    have he : value f = φ := by
      funext g
      exact congrArg φ (pair_projections F G g)
    intro y
    rw [he]
    exact hρ.translate hφ hx y
  have hadd (v v' : X.Space) (s s' : S) (hv : R v s) (hv' : R v' s') :
      R (v + v') (s + s') := by
    intro y
    rw [map_add]
    exact (Lp.coeFn_add (ρ y v).val (ρ y v').val).trans
      (EventuallyEq.add (hv y) (hv' y))
  have hsmul (c : ℂ) (v : X.Space) (s : S) (hv : R v s) : R (c • v) (c • s) := by
    intro y
    rw [map_smul]
    exact (Lp.coeFn_smul c (ρ y v).val).trans (EventuallyEq.const_smul (hv y) c)
  have hdiff (v : V) (s : S) (hv : R v.val s) (Y : GroupLieAlgebra I H) :
      R (lieDerivative I σ Y v.val) (fun b => plotSmoothDifferential F G D.hsmooth Y (s b)) := by
    intro y
    let J : X.Space →L[ℂ] Lp ℂ 2 X.measure := Submodule.subtypeL _
    let B := J.comp (boundedAction ρ hρ.norm y)
    let p (q : Q) := AdelicGroupPoints.map F X.P G X.p
      (AdelicGroupPoints.map F M X.P X.l q.2.out) * q.1.val
    let a (q : Q) := infinite F G (p q * y)
    let b (q : Q) := finite F G (p q * y)
    have horbit (u : H) : ⇑(B (σ u v.val)) =ᵐ[X.measure] fun q => (s (b q)).val (a q * u) := by
      change ⇑(J (ρ y (ρ (arch u) v.val))) =ᵐ[X.measure] _
      rw [← Module.End.mul_apply, ← map_mul]
      refine EventuallyEq.trans (hv (y * arch u)) ?_
      refine Eventually.of_forall fun q => ?_
      change value s (p q * (y * arch u)) = (s (b q)).val (a q * u)
      rw [← mul_assoc]
      simp only [value, a, b, arch, map_mul, finite_ofInfinite, infinite_ofInfinite, mul_one]
    exact orbit_derivative_ae σ B v.property a (fun q => (s (b q)).val)
      (fun q => (isPlotSmooth_iff_contMDiff F G D.hsmooth _).mp (s (b q)).property) horbit Y
  let Dv := SmoothVectorManifold.envelopingAction I σ
  let Df := plotSmoothEnvelopingAction F G D.hsmooth D.hcalc
  intro Z
  change R (Dv Z w).val (fun b => Df Z (f b))
  induction Z using complexEnveloping_induction with
  | h1 => simpa only [map_one, Module.End.one_apply] using hinit
  | hadd U W hu hw =>
    simp only [map_add, LinearMap.add_apply]
    exact hadd (Dv U w).val (Dv W w).val (fun b => Df U (f b)) (fun b => Df W (f b)) hu hw
  | hsmul c U hu =>
    simp only [map_smul, LinearMap.smul_apply]
    exact hsmul c (Dv U w).val (fun b => Df U (f b)) hu
  | hgen Y U hu =>
    have he : (Dv (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y)) (Dv U w)).val =
        lieDerivative I σ Y (Dv U w).val :=
      (SmoothVectorManifold.envelopingAction_ι_tmul I σ 1 Y (Dv U w)).trans (one_smul ℂ _)
    simp only [map_mul, Module.End.mul_apply, Df, plotSmoothEnvelopingAction_real_generator]
    rw [he]
    exact hdiff (Dv U w) (fun b => Df U (f b)) hu Y

end Langlands.Stabilization.Spectral
