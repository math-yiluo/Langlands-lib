import Langlands.Stabilization.Local.TwistedMeasuredSpectrum
import Langlands.Stabilization.Local.TwistedMeasuredDefectProof
import Langlands.Stabilization.Local.TwistedLatticeProof
import Langlands.Stabilization.Local.ProjectedLatticeProof
import Langlands.GroupScheme.Reductive.RationalPointDensityProof
import Langlands.Stabilization.Local.HeightChangeProof
import Langlands.Stabilization.Local.EpsilonSpectrumProof
import Langlands.Stabilization.Local.EndoscopicSpectrumProof
import Langlands.Stabilization.Local.Schwartz.CoefficientProof
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof

/-! # The effect of compact correction on Fourier coefficients and Schwartz representatives -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted EndoscopicSpectrum
open HarmonicAnalysis HarishChandraSchwartz Spectral Schwartz
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v w z

private theorem finite_correction {V : Type z} [AddCommGroup V] [Module ℝ V]
    {Λ : AddSubgroup V} (full : FullLattice Λ)
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {H : HeightChart G Λ} {Idx : Type} (O : OrbitalChart H Idx)
    (x y : O.almost.Q) (c : O.compact.Q) (eq : x = y + O.ofCompact c) :
    FiniteCorrection O x y := by
  obtain ⟨hfin, hrapid⟩ := (orbitalClassCoefficient O).2 c
  refine ⟨⟨_, hfin, ?_⟩, ?_, ?_⟩
  · intro a ha
    have hz : O.component a (O.ofCompact c) = 0 := not_not.mp ha
    rw [eq, map_add, hz, add_zero]
  · intro χ hy
    obtain ⟨g, hg, he⟩ := (EpsilonSpectrum.compactSpectrum orbitalClassCoefficient
      (fun x : V => x) O c).1 χ
    refine ⟨g, hg, ?_⟩
    rw [← he, eq]
    funext t
    have hc := hrapid {χ} χ (Set.mem_singleton _)
    have h := (rapid_summable fourierSeries full hy t).tsum_add
      (rapid_summable fourierSeries full hc t)
    simpa only [classSpectralFunction, series, classCoefficient, map_add, mul_add,
      Pi.add_apply] using h
  · intro κ coroot π
    have corr := ((EpsilonSpectrum.epsilonSpectrum (EndoscopicSpectrum.linear fourierSeries)
      orbitalClassCoefficient).2 full coroot O π).1
    have eq' : y = x + O.ofCompact (-c) := by rw [eq, map_neg, add_neg_cancel_right]
    exact ⟨fun hx => (corr _ _ _ eq' hx).1, fun hy => (corr _ _ _ eq hy).1⟩

set_option maxHeartbeats 1800000 in
theorem twistedMeasuredSpectrum : TwistedMeasuredSpectrumStatement.{v,w,z} := by
  intro F _ _ _ _ _ X M t L C N _ _ _ _ G U D S H P O A R B I J hi hj exp
  obtain ⟨rep, ⟨c, hc⟩, _⟩ := (twistedMeasuredDefect R).2.2 B I J hi hj exp
  obtain ⟨u, hu⟩ := rep.2.2.2.2
  refine ⟨u, hu, ?_⟩
  intro A₀ i E _ _ _ roots Rr V
  obtain ⟨_, full, e, he⟩ :=
    twistedLattice projectedLattice reductiveRationalPointDensity M V
  refine ⟨e, he, (Epsilon.heightChange.{0,0,0,z,0,0} orbitalQuotient (chart M) e).1, ?_⟩
  intro T W f
  have eq : T.classes (epsilon C B.coord f) =
      T.classes (R.difference f.val) + W.ofCompact (c f) := by
    exact (congrArg T.classes (hc f).1).trans
      ((map_add T.classes _ _).trans (congrArg (_ + ·) (T.compact (c f))))
  refine ⟨finite_correction full W _ _ _ eq, ?_⟩
  intro κ coroot π hs
  have span := (((EpsilonSpectrum.epsilonSpectrum (EndoscopicSpectrum.linear fourierSeries)
    orbitalClassCoefficient).2 full coroot W π).1 _ _ _ eq hs).2
  have localClass : W.almost.classOf (T.test (u f)) = T.classes (epsilon C B.coord f) :=
    (T.classOf (u f)).symm.trans (congrArg T.classes (hu f).1)
  have spec := (congrArg (HasSpectrum W coroot (Submodule.span ℂ π)) localClass).mpr span
  refine ⟨(hu f).2.imp fun K hK => ?_, ?_, ?_, ?_⟩
  · rw [T.val]
    exact hK
  · intro p hp
    change W.almost.eval p (W.almost.classOf (T.test (u f))) = _
    rw [localClass]
    exact (T.eval p _).trans (rep.1 f p hp)
  · rintro _ ⟨χ, hχ, rfl⟩
    erw [← (orbitalClassCoefficient W).1 χ (T.test (u f))]
    exact spec.1 χ hχ
  · intro χ hχ
    obtain ⟨g, hg, h⟩ := spec.2 χ hχ
    refine ⟨g, hg, ?_⟩
    unfold spectralFunction
    erw [← (orbitalClassCoefficient W).1 χ (T.test (u f))]
    exact h

end Langlands.Stabilization.Local.Twisted
