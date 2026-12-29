import Langlands.Stabilization.Local.TwistedThetaSpectrum
import Langlands.Stabilization.Local.SpectralChangeProof
import Langlands.Stabilization.Local.CompactThetaProof
import Langlands.Stabilization.Local.EndoscopicSpectrumProof
import Langlands.Stabilization.Local.EpsilonSpectrumProof
import Langlands.Stabilization.Local.Schwartz.CoefficientProof

/-! # Weighted characters and the spectrum of the compact theta recursion -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open HarmonicAnalysis Spectral Weighted Schwartz EndoscopicSpectrum
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w z

theorem twistedThetaSpectrum : TwistedThetaSpectrumStatement.{w,z} := by
  intro F _ _ _ _ _ M N _ _ G L D S H A O rep l V _ _ Λ full e T κ coroot rat B π
  obtain ⟨σ, ⟨hσ, prob⟩, _⟩ := (spectralMeasure Λ full).2.2.1
  have linearity := (EndoscopicSpectrum.linear fourierSeries full coroot).2 B
  obtain ⟨U, hu⟩ := (linearity (Submodule.span ℂ π)).1
  have ordinary (g : N) (f : (G g).tests.Test) :
      HasSpectrum B coroot (Submodule.span ℂ π) (T.classes (O.φ l g f)) := by
    by_cases he : l = g
    · subst g
      rw [O.diagonal]
      erw [T.compact]
      exact (EpsilonSpectrum.compactSpectrum orbitalClassCoefficient coroot B _).2 _
    by_cases h : l < g
    · apply (linearity π).2
      apply has_iff.mpr
      rintro χ ⟨i, rfl⟩
      let C := A.model l g h
      let E := C.e.symm.trans e
      have fullC : FullLattice (heightLattice C.n) := ⟨C.n, Pi.basisFun ℝ _, rfl⟩
      obtain ⟨d, hd, _, _, _, transport⟩ := spectralChange E fullC full
      obtain ⟨J, hj, hs, hjd⟩ := rat g h i f d hd
      let W := fun t => C.P.spectrum.weighted (A.index l g h i) t f
      have eq : classCoefficient B (A.trace l i) (T.classes (O.φ l g f)) =
          torusCoefficient σ (imaginaryRestriction J) := by
        have hJ : imaginaryRestriction J = W ∘ d := funext hjd
        rw [hJ]
        funext x
        obtain ⟨y, rfl⟩ := e.surjective x
        have ht := (transport C.σ σ).2 W (C.e y)
        have hy : E (C.e y) = e y := by simp [E]
        rw [hy] at ht
        refine Eq.trans ?_ ht.symm
        unfold classCoefficient B
        exact (congrArg (A.trace l i) (T.component y (O.φ l g f))).trans (rep l g h f i y)
      rw [eq]
      have hf := (fourierSeries Λ full σ).2.1 _ hs
      exact ⟨hf.1, J, hj, hf.2⟩
    rw [O.off l g (fun le => h (lt_of_le_of_ne le he)), LinearMap.zero_apply, map_zero]
    exact (hu _).mp U.zero_mem
  refine ⟨ordinary, ?_⟩
  have recursion := ((CompactSystem.compactThetaStatement S (O.φ l)).2.2 H.δ H.q
    H.density (O.conjugation l)).1
  intro g x
  induction g using WellFoundedLT.induction with
  | ind g ih =>
    obtain ⟨f, hf⟩ := (G g).tests.kernel.mkQ_surjective x
    change (G g).tests.classOf f = x at hf
    rw [← hf, recursion, map_sub, map_sum]
    apply (hu _).mp
    refine U.sub_mem ((hu _).mpr (ordinary g f)) (U.sum_mem fun k hk => ?_)
    exact (hu _).mpr (ih k (Finset.mem_filter.mp hk).2 _)

end Langlands.Stabilization.Local.Twisted
