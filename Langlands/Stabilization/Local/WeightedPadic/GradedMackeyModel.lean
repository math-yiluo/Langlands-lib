import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyCells
import Langlands.Stabilization.Local.WeightedPadic.TemperedSectionEmbedding
import Langlands.Representation.Exponents.ArbitraryParabolicQuotientCompactProof
import Langlands.Representation.Induction.CompactQuotientProof

/-! # The compact model at a unitary parameter -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic Generation InducedSections
open scoped Endoscopy.SimultaneousTransfer.PointInstances InducedSections
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

private theorem haarChar_borel {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [meas : MeasurableSpace H] [BorelSpace H] (φ : H ≃ₜ* H) :
    (letI : MeasurableSpace H := borel H
     letI : BorelSpace H := ⟨rfl⟩
     mulEquivHaarChar φ) = mulEquivHaarChar φ := by
  have h : meas = borel H := BorelSpace.measurable_eq
  subst meas
  rfl

private theorem half_ratio (Q : SourceLevi M N) (U : Subgroup (rationalPoints M.G))
    (hu : Q.L.chart.U = U) (hU : IsClosed (U : Set (rationalPoints M.G)))
    (hn : pointImage (Q.L.levi ≫ Q.L.incl) ≤ Subgroup.normalizer (U : Set (rationalPoints M.G)))
    (m : rationalPoints N.G) :
    (HaarModulus.closedHalfCharacter U hU _ hn (leviEquiv Q m) : ℂ) =
      (Q.L.chart.root m : ℂ) / (Q.L.chart.root 1 : ℂ) := by
  subst U
  let := Q.L.chart.closed.locallyCompactSpace
  let n : Subgroup.normalizer (Q.L.chart.U : Set (rationalPoints M.G)) :=
    ⟨(leviEquiv Q m).val, hn (leviEquiv Q m).property⟩
  have he : HaarModulus.normalizerConj Q.L.chart.U n = TemperedInduction.ordinaryAd Q m := by
    ext a : 1
    apply Subtype.ext
    change (leviEquiv Q m).val * a.val * (leviEquiv Q m).val⁻¹ = _
    rw [show (leviEquiv Q m).val = Q.L.chart.i m from (Q.L.points m).symm,
      ← TemperedInduction.ordinaryAd_mul, mul_inv_cancel_right]
  rw [HaarModulus.closedHalfCharacter_eq, HaarModulus.halfCharacter_apply,
    HaarModulus.restrictCharacter_apply, HaarModulus.normalizerCharacter_apply, he,
    haarChar_borel, TemperedInduction.char_ordinaryAd, NNReal.sqrt_sq]
  simp

variable (Q : SourceLevi M N) {E : Type} [AddCommGroup E] [Module ℝ E]
  {Λ : AddSubgroup E} (d : Weighted.HeightImage N.α ≃+ Λ) (τ : TemperedOmega.{u} N)
  (s : RealTorus Λ)

private theorem eval_mem (v : Induction.SmoothFunctions (parabolic Q)
    (coefficient Q (τ.imaginaryTwist d s).π)) :
    Induction.eval _ (coefficient Q (τ.imaginaryTwist d s).π) v ∈ sections Q d τ s := by
  refine ⟨Induction.eval_isLocallyConstant (parabolic Q) (coefficient Q (τ.imaginaryTwist d s).π) v, ?_⟩
  intro m a x
  let u : pointImage (Q.L.radical ≫ Q.L.incl) := ⟨a.val,
    (le_of_eq Q.L.range) a.property⟩
  let q : parabolic Q := ⟨_, (decomp Q).levi_le (leviEquiv Q m).property⟩ *
    ⟨_, (decomp Q).unipotent_le u.property⟩
  have hq : Q.L.chart.i m * a.val = q.val := congrArg (· * a.val) (Q.L.points m)
  rw [hq, Induction.eval_covariant]
  change (HaarModulus.closedHalfCharacter _ (radicalClosed Q) _ (decomp Q).le_normalizer q : ℂ) •
    (τ.imaginaryTwist d s).π.representation ((leviEquiv Q).symm ((decomp Q).projection q)) _ = _
  rw [closedHalfCharacter_eq_comp_projection (decomp Q) (radicalClosed Q)
    (isUnimodularModulus_pointImage_radical Q.L.incl Q.L.radical Q.L.parabolic.isClosedSubgroup
      Q.L.unipotent.1), MonoidHom.comp_apply, show (decomp Q).projection q = leviEquiv Q m from
        (decomp Q).projection_mul (leviEquiv Q m) u,
    half_ratio Q _ Q.L.range, ContinuousMulEquiv.symm_apply_apply,
    inducingFactor, mul_smul]
  exact congrArg (fun w : τ.π => ((Q.L.chart.root m : ℂ) / (Q.L.chart.root 1 : ℂ)) • w)
    (TemperedOmega.imaginaryTwist_apply d τ s m
      (Induction.eval (parabolic Q) (coefficient Q (τ.imaginaryTwist d s).π) v x))

variable {D : Chart M}

set_option maxHeartbeats 1000000 in
theorem series_model (S : Series.{u} D) (s : RealTorus D.lattice) :
    Model D.Q (S.τ.imaginaryTwist D.d s).π S.τ.A.toLinearMap (S.action.ρ s) (S.action.origin s) := by
  obtain ⟨R, _, h⟩ := S.induces
  let σ := coefficient D.Q (S.τ.imaginaryTwist D.d s).π
  let P := parabolic D.Q
  let : CompactSpace (Induction.LeftQuotient P) :=
    arbitraryParabolicQuotientCompact F M.G M.D.reductive _ D.Q.L.incl D.Q.L.parabolic
  let j : sections D.Q D.d S.τ 0 →ₗ[ℂ] Induction.SmoothFunctions P σ :=
    (embed D.Q D.d S.τ R S.action s h).toLinearMap
  let k := j.codRestrict (Induction.compactFunctions P σ)
    (fun v => (Induction.isClosed_quotientSupport P σ (j v)).isCompact)
  have hk : Function.Bijective k := by
    constructor
    · intro v w he
      exact embed_injective D.Q D.d S.τ R S.action h s
        (congrArg (fun z : Induction.CompactFunctions P σ => z.val) he)
    · intro v
      let f : sections D.Q D.d S.τ s := ⟨Induction.eval P σ v.val, eval_mem D.Q D.d S.τ s v.val⟩
      refine ⟨(R s).symm f, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      exact congrArg (fun w : sections D.Q D.d S.τ s => w.val) ((R s).apply_symm_apply f)
  refine ⟨LinearEquiv.ofBijective k hk, ?_, ?_⟩
  · intro g v
    exact Subtype.ext (Subtype.ext (Subtype.ext (funext (h.1 s g v))))
  · intro v y y' hy
    have ht := h.2 s 1 v y 1 y' (by
      rw [mul_one, D.Q.L.origin, map_one, one_mul]
      exact hy)
    have he : (Weighted.twistedHeight D.N.α).height 1 = 0 := by
      simp [HeightChart.height, Weighted.twistedHeight]
    rw [he, map_zero, show phase 0 s = 1 by simp [phase], mul_one, map_one, map_one] at ht
    exact ht

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
