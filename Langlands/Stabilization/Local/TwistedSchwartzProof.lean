import Langlands.Stabilization.Local.TwistedSchwartz

/-! # Transport of the spectral realization to the twisted source -/

noncomputable section
namespace Langlands.Stabilization.Local.Twisted
open Endoscopy Endoscopy.SimultaneousTransfer Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe v z w

private theorem projectedSpectrum
    (hc : Epsilon.HeightChangeStatement.{0,0,0,v,z,w}) (hq : QuotientStatement.{0,0})
    (hr : EpsilonSchwartz.RealizedStatement.{v,0,0,z,w})
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    {U : Type v} [AddCommGroup U] [Module ℝ U] {Λ : AddSubgroup U}
    (hl : Spectral.FullLattice Λ) (e : HeightImage M.α ≃+ Λ)
    (T : HeightChange (chart M) e) : SpectralConclusion.{v,z,w} M e T := by
  intro X t L C Y _ Z _ A B θO θE h κ coroot π f ho he
  let O := ((chart M).reindex e).orb
  let P := T.classes.toLinearMap
  have ht := (hc hq (chart M) e).2 T X.tests A.index B.index (exceptional t B.P.value)
    L.L.regular C.invariant.integral (C.E.integral C.stable) A.param (θO - θE) (epsilon C B) h
  have sub : P.comp (θO - θE) = P.comp θO - P.comp θE := by
    apply LinearMap.ext
    intro x
    exact map_sub P (θO x) (θE x)
  have spec (σ : Set (O.compact.Q →ₗ[ℂ] ℂ)) :=
    hr hl coroot O X.tests A.index B.index (exceptional t B.P.value) L.L.regular
      C.invariant.integral (C.E.integral C.stable) (A.param.reindex e)
      (P.comp (θO - θE)) (P.comp θO) (P.comp θE) (P.comp (epsilon C B)) σ ht
  obtain ⟨hπ, hspan⟩ := (spec π).2.1 sub f ho he
  obtain ⟨ψ, hψ, hs⟩ := (spec (Submodule.span ℂ π)).2.2 f hspan
  obtain ⟨φ, rfl⟩ := T.test.surjective ψ
  refine ⟨hπ, hspan, φ, ?_, hs⟩
  exact T.classes.injective ((T.classOf φ).trans hψ)

/-- Use the character coordinates of the local map and the projected
coordinates of the spectral series on the same rational points. -/
theorem twistedSchwartz : TwistedSchwartzStatement.{v,z,w} := by
  intro ht hp hd hq hc hr F _ _ _ _ _ M G _ A₀ i E _ _ _ R Rr m δ V
  obtain ⟨_, hl, e, he⟩ := ht hp hd M V
  exact ⟨e, he, (hc hq (chart M) e).1, projectedSpectrum hc hq hr M hl e⟩

end Langlands.Stabilization.Local.Twisted
