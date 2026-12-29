import Langlands.Stabilization.Local.TwistedTransferSpectrum
import Langlands.Stabilization.Local.EndoscopicPeriodsProof
import Langlands.Stabilization.Local.InducedSpectrumProof
import Langlands.Stabilization.Local.Schwartz.FourierSeriesProof

/-! # Descent of the spectrum in the two character expansions -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open HarmonicAnalysis Spectral Weighted Schwartz EndoscopicSpectrum LatticeDescent
open Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe z

private theorem traceSum_apply {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} (E : LeviTransfers L) (π : TraceFamily E) (x : M.tests.Q) :
    traceSum E π x = ∑ j, π j ((E.levi j).transfer x) := by
  rw [traceSum, LinearMap.sum_apply]
  rfl

theorem twistedTransferSpectrum : TwistedTransferSpectrumStatement.{z} := by
  intro F _ _ _ _ _ X M L E V _ _ Λ full e T κ r q
  have van (χ) (A : EllipticExpansion E e r q χ) (j) (y) (hy : y ∉ Λ) :
      A.π j (A.Φ j y) = 0 := by
    obtain ⟨ν, hν, hnot⟩ := LatticeDescent.separate full hy
    obtain ⟨ρ, hm, he, ht⟩ := A.twists ν hν
    rw [A.unique ρ hm he] at ht
    by_contra hn
    exact hnot (mul_right_cancel₀ hn ((ht j y).symm.trans (one_mul _).symm))
  refine ⟨van, ?_⟩
  intro B π
  have lin := EndoscopicSpectrum.linear.{z,0,0} fourierSeries full r
  obtain ⟨U, hu⟩ := lin.1
  apply (lin.2 B π).2
  apply has_iff.mpr
  intro χ hχ
  have component : classCoefficient B χ (T.classes q) =
      fun x : Λ => χ ((sourceChart M).component (e.symm x) q) := by
    funext x
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply]
    exact congrArg χ (T.component y q)
  rw [component]
  apply (hu _).mp
  change SpectralExpansion E e r q χ at hχ
  rcases hχ with hA | hp
  · obtain ⟨A⟩ := hA
    let c (j : E.Idx) (y : V) := A.π j (A.Φ j y)
    have each (j : E.Idx) : (fun x : Λ => c j x) ∈ U := by
      apply (hu _).mpr
      exact (EndoscopicSpectrum.restriction full (A.multiples j) r (c j)
        (van χ A j) (fun y hy => by unfold c; rw [A.support j y hy, map_zero])
        (A.spectrum j)).1
    have heq : (fun x : Λ => χ ((sourceChart M).component (e.symm x) q)) =
        ∑ j, (fun x : Λ => c j x) := by
      funext x
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply, ← A.eq, Finset.sum_apply]
      refine (traceSum_apply E A.π ((sourceChart M).component y q)).trans ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold c
      exact congrArg (A.π j) (A.matched j y).symm
    rw [heq]
    exact U.sum_mem fun j _ => each j
  · refine (Submodule.span_le.mpr ?_ : Submodule.span ℂ {c | ProjectedTerm M e r c} ≤ U) hp
    intro c hc
    change ProjectedTerm M e r c at hc
    obtain ⟨R, _, W, ha, hm, Γ, a, P, J, s, hg, _, rays, τ, v, f, Z, b, K,
      hinj, hzero, hslice, hs, rfl⟩ := hc
    let B' := ((chart R).reindex a).orb
    exact (hu _).mpr ((Projection.projection fourierSeries P hg s r rays B' τ v f b K
      hinj hzero hslice hs).2.1)

end Langlands.Stabilization.Local.Twisted
