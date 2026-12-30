import Langlands.Endoscopy.LieGlobal.IntegratedPoisson
import Langlands.Endoscopy.LieGlobal.ParabolicEigenvalueProof
import Langlands.Endoscopy.LieGlobal.ParabolicCoverProof
import Langlands.Endoscopy.LieGlobal.LieSchwartzProof
import Langlands.Endoscopy.LieGlobal.ChamberIntegrabilityProof

/-! # Convergent integration of the conjugated Poisson formula -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.RankinSelbergGlobal GroupScheme

universe u

theorem thetaConverges {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {n : ℕ} (c : Lie.FiniteCoordinates G n)
    {f : Additive (lieKernel G (Adeles k)) → ℂ} (hf : IsLieSchwartz c f)
    (he : EllipticContributions f) : ThetaConverges f := by
  have hp : AvoidsRationalParabolics f := by
    intro g X hX T i hi ν hν α hα
    exact parabolicEigenvalue hG (he g X hX) i hi ν hν _
      ⟨fun _ h => h.1, fun h => (h hα).2 rfl⟩
  obtain ⟨m, d, Δ, hΔ, w, hw⟩ := parabolicCover hG
  let : Fintype Δ := hΔ
  have hd := (lieSchwartz c hf).1 d
  exact ⟨fun g => ((lieThetaDescent c hf).2.2 g).2.summable,
    chamberIntegrability hG d hd w (hw f hp)⟩

theorem integratedPoisson : IntegratedPoissonStatement.{u} := by
  intro k _ _ G _ _ hG n c B hB ψ hψ f hf he he'
  have hf' := (lieSchwartz c hf).2 B ψ hψ
  refine ⟨thetaConverges hG c hf he, thetaConverges hG c hf' he', ?_⟩
  have h : lieTheta (lieFourier c B ψ f) = lieTheta f := by
    funext z
    exact (adjointPoisson c B hB ψ hψ f hf z.out.val⁻¹).2.tsum_eq
  rw [h]

end Langlands.Endoscopy.LieGlobal
