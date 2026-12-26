import Langlands.Stabilization.Local.WeightedReal.RealFullStable

/-! # Stable evaluation, regular germs and descent for the full real Levi -/

noncomputable section

open Filter Langlands Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer Transfer.Archimedean GeometricTransfer ArchIntegrals
open scoped CategoryTheory.MonObj TensorProduct Manifold ContDiff SimultaneousTransfer.PointInstances
  Transfer.Archimedean RealStable

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Local.WeightedReal

variable (Y : RealStable) (U : Set Y.points)

private abbrev auxTestCoord := HaarLine.testCoord Y.dh (upstairs Y.S Y.W Y.k).Q
private abbrev auxDistCoord := HaarLine.distCoord Y.dh ↥(auxiliaryOver Y.S Y.W Y.k U)

private lemma stabilize_coord (f : realAuxTests Y) :
    Y.measuredCoord (realStabilize Y f) = stabilize Y.S Y.W Y.k Y.T (auxTestCoord Y f) := by
  induction f using TensorProduct.inductionOn with
  | tmul f n =>
    change HaarLine.coord Y.dh n • stabilize Y.S Y.W Y.k Y.T f =
      stabilize Y.S Y.W Y.k Y.T (HaarLine.coord Y.dh n • f)
    rw [map_smul]
  | add f g hf hg => simp only [map_add, hf, hg]

private lemma forget_coord (R : OrbitRepresentatives Y.θ U) (d : Y.measuredOver U) :
    auxDistCoord Y U (realForgetStable Y U R d) =
      forgetStable Y.S Y.W Y.k Y.T R (Y.distCoord U d) := by
  induction d using TensorProduct.inductionOn with
  | tmul d m =>
    change HaarLine.dualCoord Y.dh m • forgetStable Y.S Y.W Y.k Y.T R d =
      forgetStable Y.S Y.W Y.k Y.T R (HaarLine.dualCoord Y.dh m • d)
    rw [map_smul]
  | add d e hd he => simp only [map_add, hd, he]

private lemma stable_value (d : Y.measuredOver U) (f : realAuxTests Y) :
    realFullStable Y U d f = realStableValue Y U d (realStabilize Y f) := by
  change (Y.distCoord U d).val (stabilize Y.S Y.W Y.k Y.T (auxTestCoord Y f)) =
    (Y.distCoord U d).val (Y.measuredCoord (realStabilize Y f))
  rw [stabilize_coord]

private lemma stable_regular (p : Regular Y.φ) (d : Y.stableOver U)
    (he : d.val.toLinearMap = Y.orbital.tests.eval p) (m : HaarLine.DualMes Y.points)
    (g : (aux Y.S Y.W).tests) (n : HaarLine.Mes Y.points) :
    realFullStable Y U (d ⊗ₜ[ℂ] m) ((upstairs Y.S Y.W Y.k).proj g ⊗ₜ[ℂ] n) =
      m n * ∑ q ∈ (Y.T p).reps, individual Y.S Y.W Y.k q g := by
  have hm : m n = HaarLine.coord Y.dh n * HaarLine.dualCoord Y.dh m := by
    change m n = HaarLine.coord Y.dh n • m (HaarLine.vector Y.dh)
    rw [← map_smul, HaarLine.expand]
  change HaarLine.dualCoord Y.dh m • d.val.toLinearMap
    (stabilize Y.S Y.W Y.k Y.T (HaarLine.coord Y.dh n • (upstairs Y.S Y.W Y.k).proj g)) = _
  rw [map_smul, he, map_smul, hm]
  change HaarLine.dualCoord Y.dh m * (HaarLine.coord Y.dh n * stable Y.S Y.W Y.k Y.T p g) = _
  rw [stable, LinearMap.sum_apply, ← mul_assoc, mul_comm (HaarLine.dualCoord Y.dh m)]

private lemma forget_inj (R : OrbitRepresentatives Y.θ U) :
    Function.Injective (realForgetStable Y U R) := by
  intro d e h
  apply (Y.distCoord U).injective
  apply forgetStable_injective Y.S Y.W Y.k Y.T R
  rw [← forget_coord, ← forget_coord, h]

private lemma stable_invariant (R : OrbitRepresentatives Y.θ U)
    (d : Y.measuredOver U) (f : realAuxTests Y) :
    realFullStable Y U d f = realAuxInvariant Y U (realForgetStable Y U R d) f := by
  change _ = (auxDistCoord Y U (realForgetStable Y U R d)).val (auxTestCoord Y f)
  rw [forget_coord]
  rfl

private lemma stable_descent (R : OrbitRepresentatives Y.θ U) (d : realAuxDists Y U) :
    (∀ f : realAuxTests Y, realStabilize Y f = 0 → realAuxInvariant Y U d f = 0) ↔
      ∃! e : Y.measuredOver U, realForgetStable Y U R e = d := by
  constructor
  · intro h
    have hraw : ∀ g : (aux Y.S Y.W).tests, (∀ p, stable Y.S Y.W Y.k Y.T p g = 0) →
        (auxDistCoord Y U d).val ((upstairs Y.S Y.W Y.k).proj g) = 0 := by
      intro g hg
      have hz : realStabilize Y ((auxTestCoord Y).symm ((upstairs Y.S Y.W Y.k).proj g)) = 0 := by
        apply Y.measuredCoord.injective
        rw [stabilize_coord, LinearEquiv.apply_symm_apply, map_zero]
        change Y.orbital.proj g = 0
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        exact (Submodule.mem_iInf _).mpr hg
      have hh := h _ hz
      change (auxDistCoord Y U d).val (auxTestCoord Y ((auxTestCoord Y).symm _)) = 0 at hh
      rwa [LinearEquiv.apply_symm_apply] at hh
    obtain ⟨e, he, _⟩ := (stableOver_iff Y.S Y.W Y.k Y.T U (auxDistCoord Y U d)).mp hraw
    have he' : realForgetStable Y U R ((Y.distCoord U).symm e) = d := by
      apply (auxDistCoord Y U).injective
      rw [forget_coord, LinearEquiv.apply_symm_apply]
      exact Subtype.ext he
    exact ⟨_, he', fun a ha => forget_inj Y U R (ha.trans he'.symm)⟩
  · rintro ⟨e, rfl, _⟩ f hf
    rw [← stable_invariant, stable_value, hf, map_zero]

theorem realFullStable_spec : RealFullStableStatement := by
  intro Y U
  refine ⟨?_, stable_value Y U, stable_regular Y U, ?_, fun R =>
    ⟨forget_inj Y U R, stable_invariant Y U R, stable_descent Y U R⟩⟩
  · intro g
    obtain ⟨f, hf⟩ := stabilize_surjective Y.S Y.W Y.k Y.T (Y.measuredCoord g)
    refine ⟨(auxTestCoord Y).symm f, Y.measuredCoord.injective ?_⟩
    rw [stabilize_coord, LinearEquiv.apply_symm_apply, hf]
  · intro P _ _ _ τ hc hs hi hg S hclosed hU f g hfg d
    rw [stable_value]
    change (Y.distCoord U d).val (Y.measuredCoord (realStabilize Y f)) =
      (Y.distCoord U d).val (Y.measuredCoord g)
    have hsub : Y.locus U ⊆ (τ ∘ Y.E.project) ⁻¹' S := fun _ hx => hU hx
    have hd := Y.orbital.supported_mono hsub (Y.distCoord U d).property
    have cut := stable_cutoffs Y.S Y.W Y.k Y.T τ hc hs hi hg S hclosed
    rw [Y.orbital.mem_supported_iff, cut.germKernel_eq] at hd
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply hd
    apply Submodule.le_topologicalClosure
    exact hfg.mono fun p hp => by rw [map_sub, hp, sub_self]

end Langlands.Stabilization.Local.WeightedReal
