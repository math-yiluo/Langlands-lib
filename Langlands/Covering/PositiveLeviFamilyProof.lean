import Langlands.Covering.PositiveLeviFamilyStatement
noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter NumberField
open scoped NNReal Classical CategoryTheory.MonObj ContDiff Manifold TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Geometry.Manifold

open Langlands.Global.PositiveRealTorus
set_option maxHeartbeats 1800000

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

-- The slice calculation follows CentralCoverLeviCenterOrbit. The generator
-- below is chosen before the function so it acts on all coordinates at once.
private theorem familyOrbit_slice (z : Z) (b : E)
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

private theorem familyOrbit_derivative (hMr : IsConnectedReductive M) :
    let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
    let := smoothChartedSpace F M hM
    ∀ (curve : ℝ → InfiniteAdelicGroupPoints F M),
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, smoothModel F m) ∞ curve →
      curve 0 = 1 → (∀ t u, curve (t + u) = curve t * curve u) → (∀ t a, Commute (curve t) a) →
    ∀ s : ℝ → E, Continuous s → s 0 = 1 → (∀ t u, s (t + u) = s t * s u) →
      (∀ t, π (s t) = ofInfinite F G (M.affinePointsTarget j A∞ (curve t))) →
    ∃ w : Z, ∀ (φ : E → ℂ) (hφ : IsSmoothFunction π φ) (z : Z) (b : E) (t : ℝ),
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
  refine ⟨w, fun φ hφ z b t => ?_⟩
  let Ψ := coverLeviCenterOrbit hM hcG j hπ hφ
  let hcM := adelicDifferentialCommutator_of_smooth F M hM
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
    rw [familyOrbit_slice hM hcG j hπ hφ z _ hslice, hComp,
      ← plotSmoothCenterAction_rightTranslation F M hM hcM hMr (curve u) z f,
      plotSmoothRightAction_apply, one_mul]
  have hSmooth : ContMDiff 𝓘(ℝ, smoothModel F m) 𝓘(ℝ, ℂ) ∞ g.val :=
    (isPlotSmooth_iff_contMDiff F M hM _).mp g.property
  have hDer := hasDerivAt_mul_smoothOneParameter curve hγ hγ0 hγadd g.val hSmooth 1 0
  simp only [one_mul, hγ0] at hDer
  have hRhs : groupDirectionalValue 𝓘(ℝ, smoothModel F m) X g.val 1 = Ψ (w * z) b₀ := by
    rw [familyOrbit_slice hM hcG j hπ hφ (w * z) b₀ hh]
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

private theorem radialTranspose {X Y : Type*} (W : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ W] (a : X → Y → ℂ) (h : ∀ y, (fun x => a x y) ∈ W) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range a)) := by
  let u (y : Y) : W := ⟨_, h y⟩
  let t : Module.Dual ℂ W →ₗ[ℂ] (Y → ℂ) := LinearMap.pi fun y =>
    Module.Dual.eval ℂ W (u y)
  apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range t)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨(LinearMap.proj x).comp W.subtype, rfl⟩

private theorem familyFlow {X : Type v} {Z : Type u} [CommRing Z] [Algebra ℂ Z]
    (Ψ : Z →ₗ[ℂ] (X → ℂ)) [FiniteDimensional ℂ (LinearMap.range Ψ)]
    (c : X → ℝ → X) (hc0 : ∀ b, c b 0 = b) (w : Z)
    (hd : ∀ z b t, HasDerivAt (fun u => Ψ z (c b u)) (Ψ (w * z) (c b t)) t)
    (g : LinearMap.range Ψ) (t : ℝ) : (fun b => g.val (c b t)) ∈ LinearMap.range Ψ := by
  let P := LinearMap.range Ψ
  let A := LinearMap.mulLeft ℂ w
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
  have hD (b : X) (u : ℝ) (f : P) :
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

/-- Lift the torus curves as in `coverPositiveLeviTranslations` and run the
central flow simultaneously on the parameter and the right argument. -/
theorem positiveLeviFamily : PositiveLeviFamilyStatement.{u, v} := by
  intro F _ _ G M _ _ T _ j _ τ i hτ hT hMr d m hG hM hcG E _ _ _ π hπ B φ hφ I hI hAnn
  obtain ⟨lift, ⟨hLift, hLiftπ⟩, _⟩ := positiveRealTorusLift F G T i hT E π hπ
  obtain ⟨D, hD, ⟨e⟩⟩ := hT
  let : Fintype D := Fintype.ofFinite D
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F M hM
  let Z := AdelicEnvelopingCenter F M hM
  let Ψ : Z →ₗ[ℂ] (B × E → ℂ) := LinearMap.pi fun p =>
    (LinearMap.proj p.2).comp (coverLeviCenterOrbit hM hcG j hπ (hφ p.1))
  let P := LinearMap.range Ψ
  let : Module.Finite ℂ (Z ⧸ I.restrictScalars ℂ) := hI
  let q := (I.restrictScalars ℂ).liftQ Ψ.rangeRestrict (by
    intro z hz
    exact Subtype.ext (funext fun p => congrFun (hAnn p.1 z hz) p.2))
  have hq : Function.Surjective q := by
    rintro ⟨_, z, rfl⟩
    exact ⟨Submodule.Quotient.mk z, rfl⟩
  let : FiniteDimensional ℂ P := Module.Finite.of_surjective q hq
  let f : P := ⟨fun p => φ p.1 p.2, ⟨1, funext fun p =>
    coverLeviCenterOrbit_apply_one hM hcG j hπ (hφ p.1) p.2⟩⟩
  let tr (k : π.ker) := LinearMap.funLeft ℂ ℂ (fun p : B × E => (p.1, k.val * p.2))
  let W := ⨆ k : π.ker, P.map (tr k)
  let : Finite π.ker := hπ.finite_ker.to_subtype
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_iSup _
  apply radialTranspose W
  intro x
  obtain ⟨⟨a, ha, hax⟩, hCent⟩ := Subgroup.mem_inf.mp x.property
  have haD : a ∈ PositiveRealTorus.subgroup F D T e :=
    (subgroup_eq_intrinsicSubgroup F D T e).ge ha
  obtain ⟨units, hUnits⟩ := (mem_subgroup_iff F D T e a).mp haD
  let v (k : D) := Real.log ((units k : ℝ≥0) : ℝ)
  let s (t : ℝ) : E := lift (expCurve T e v t)
  let curve := archimedeanExpCurve T e τ v
  have hs : Continuous s := hLift.comp (continuous_expCurve T e v)
  have hs0 : s 0 = 1 := by simp only [s, expCurve_zero, map_one]
  have hsAdd (t u : ℝ) : s (t + u) = s t * s u := by simp only [s, expCurve_add, map_mul]
  have hsπ (t : ℝ) : π (s t) =
      ofInfinite F G (M.affinePointsTarget j (CommAlgCat.of F (InfiniteAdeleRing F)) (curve t)) := by
    change π (lift (expCurve T e v t)) = _
    rw [hLiftπ, ← hτ, map_comp_apply_of_hom, map_expCurve_eq_ofInfinite, map_ofInfinite]
  have hsEnd : π (s 1) = π x.val := by
    change π (lift (expCurve T e v 1)) = π x.val
    rw [hLiftπ, expCurve_one_log, hUnits]
    exact hax
  let A := CommAlgCat.of F (InfiniteAdeleRing F)
  let : T2Space (↑A) := inferInstanceAs (T2Space ((w : NumberField.InfinitePlace F) → w.Completion))
  have hMInj : Function.Injective (M.affinePointsTarget j A) :=
    (isClosedEmbedding_affinePointsTarget M G A j).injective
  have hAInj : Function.Injective (ofInfinite F G) := fun _ _ he => by
    simpa only [infinite_ofInfinite] using congrArg (infinite F G) he
  have hCentral (b : InfiniteAdelicGroupPoints F M) : Commute (curve 1) b := by
    change curve 1 * b = b * curve 1
    apply hMInj
    apply hAInj
    rw [map_mul, map_mul, map_mul, map_mul, ← hsπ 1, hsEnd, ← map_ofInfinite]
    exact ((Subgroup.mem_centralizer_iff.mp hCent) (map F M G j (ofInfinite F M b)) ⟨_, rfl⟩).symm
  obtain ⟨hSmooth, hEvery⟩ := positiveRealTorusCentralCurve F D T e M τ m hM hMr v
  obtain ⟨w, hd⟩ := familyOrbit_derivative hM hcG j hπ hMr curve hSmooth
    (archimedeanExpCurve_zero T e τ v) (archimedeanExpCurve_add T e τ v)
    (hEvery hCentral) s hs hs0 hsAdd hsπ
  have hMoved : (fun p : B × E => φ p.1 (s 1 * p.2)) ∈ P :=
    familyFlow Ψ (fun p u => (p.1, s u * p.2)) (fun p => by simp [hs0]) w
      (fun z p u => hd (φ p.1) (hφ p.1) z p.2 u) f 1
  let k : π.ker := ⟨(s 1)⁻¹ * x.val, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsEnd, inv_mul_cancel]⟩
  apply (le_iSup (fun k : π.ker => P.map (tr k)) k)
  refine ⟨_, hMoved, funext fun p => ?_⟩
  change φ p.1 (s 1 * (k.val * p.2)) = φ p.1 (x.val * p.2)
  exact congrArg (φ p.1) (by dsimp only [k]; group)

end Langlands.Covering.CentralCover
