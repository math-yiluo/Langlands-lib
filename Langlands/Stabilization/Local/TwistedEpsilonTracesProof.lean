import Langlands.Stabilization.Local.TwistedEpsilonTraces
import Langlands.Stabilization.Local.TwistedMeasuredDefectProof
import Langlands.Stabilization.Local.TwistedThetaSpectrumProof
import Langlands.Stabilization.Local.TwistedTransferSpectrumProof
import Langlands.Stabilization.Local.HeightChangeProof

/-! # The ordinary and transferred estimates in the epsilon formula -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w z

/-- A single linear lift of the measured defect has the Schwartz and rationality
properties on the span of every aligned family satisfying the two spectral hypotheses. -/
theorem twistedEpsilonTraces : TwistedEpsilonTracesStatement.{v,w,z} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R B I J hi hj exp
  -- Fix the lift before choosing any trace or lattice coordinates.
  obtain ⟨⟨hreg, -, -, -, u, hu⟩, ⟨c, hc⟩, -⟩ := (twistedMeasuredDefect R).2.2 B I J hi hj exp
  refine ⟨u, fun f => ⟨(hu f).1, (hu f).2, ?_⟩⟩
  intro Y hY V _ _ Λ full e a T κ r χ aligned rat expansion W π
  obtain ⟨T'⟩ := (Epsilon.heightChange.{0,0,0,z,0,0} orbitalQuotient (chart (G ⊥)) a).1
  let p := S.compactTheta (O.φ ⊥) ⊤ (R.top f.val)
  let q := R.endoscopicClass f.val

  -- Compare the two ordinary coefficient sequences at the same lattice point.
  have ord : HasSpectrum W r π (T.classes (R.bottom.symm p)) := by
    have ht := (twistedThetaSpectrum Y O hY ⊥ full a T' r rat).2 ⊤ (R.top f.val)
    apply has_iff.mpr
    rintro _ ⟨i, rfl⟩
    have eq : classCoefficient W (χ i) (T.classes (R.bottom.symm p)) =
        classCoefficient ((chart (G ⊥)).reindex a).orb (Y.trace ⊥ i) (T'.classes p) := by
      funext y
      have left := T.component (e.symm y) (R.bottom.symm p)
      have right := T'.component (a.symm y) p
      rw [e.apply_symm_apply] at left
      rw [a.apply_symm_apply] at right
      exact (congrArg (χ i) left).trans ((aligned i y p).trans (congrArg (Y.trace ⊥ i) right).symm)
    rw [eq]
    exact has_iff.mp ht _ (Submodule.subset_span ⟨i, rfl⟩)

  -- Every chosen trace belongs to the span covered by spectral descent.
  have endo : HasSpectrum W r π (T.classes q) := by
    have ht := (twistedTransferSpectrum C.E full e T r q).2
    apply has_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact has_iff.mp ht _ (Submodule.subset_span (expansion i))

  -- The link subtracts endoscopic theta from ordinary theta (MW VIII.4.4, p. 976).
  have eq : T.classes (epsilon C B.coord f) =
      T.classes (R.bottom.symm p) - T.classes q + W.ofCompact (c f) := by
    have eq' : R.difference f.val = R.bottom.symm p - q := R.bottom.symm.map_sub _ _
    rw [(hc f).1, eq', map_add, map_sub]
    exact congrArg (fun x => T.classes (R.bottom.symm p) - T.classes q + x) (T.compact (c f))
  have correction := (EpsilonSpectrum.epsilonSpectrum (EndoscopicSpectrum.linear fourierSeries)
    orbitalClassCoefficient).2 full r W π
  have span := (correction.2 _ _ _ _ eq ord endo).2
  refine ⟨span, ?_⟩

  -- The pullback of each trace sees exactly the coefficients of the class.
  have localClass : W.almost.classOf (T.test (u f)) = T.classes (epsilon C B.coord f) :=
    (T.classOf (u f)).symm.trans (congrArg T.classes (hu f).1)
  rw [← localClass] at span
  have good (ψ : W.compact.Q →ₗ[ℂ] ℂ) (hψ : ψ ∈ Submodule.span ℂ π) :=
    (congrArg (Good r) ((orbitalClassCoefficient W).1 ψ (T.test (u f)))).mp
      (has_iff.mp span ψ hψ)
  refine ⟨(hu f).2.imp fun K hK => ?_, ?_, ?_, fun ψ hψ => (good ψ hψ).2⟩
  · rw [T.val]
    exact hK
  · intro j hj'
    change W.almost.eval j (W.almost.classOf (T.test (u f))) = _
    rw [localClass]
    exact (T.eval j _).trans (hreg f j hj')
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact (good ψ hψ).1

end Langlands.Stabilization.Local.Twisted
