import Langlands.Endoscopy.CoTempered.StarNormalization
import Langlands.Endoscopy.CoTempered.DiagramNormalizationProof
import Langlands.Endoscopy.CoTempered.DiagramGammaProof

/-! # Scalar comparison for the two residual normalizations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure

universe u g

private theorem block_dual (X : StarFactors.{u}) :
    IsConjugateSelfDual (((weilAction X.lift).prodTrivial SL₂).prodTrivial SL₂) X.gl.val := by
  have h := X.dual
  cases e : X.lift <;> rw [e] at h <;> exact h

private theorem conjugate_eq (X : StarFactors.{u}) : conjugateBlock X.lift X.gl = X.conjugateGL := by
  unfold StarFactors.conjugateGL
  cases X.lift <;> rfl

/-- Compare the two normalizations at lifts with the same representative,
using the same self-dual measure for the trace character. -/
theorem starNormalization : StarNormalizationStatement.{u,g} := by
  intro X μ d T G _ _ _ _ Q L U D R M M₀ _ _ _ _ P P₀ w w₀ I hw hw₀ h a b common
  have hgraded := (diagramNormalization μ X.measureE X.gl (associatedArtinRep X.ψ₀)
    X.φπ₀ T w w₀ I (hw.trans hw₀.symm)).2
  rw [hw, hw₀] at hgraded
  obtain ⟨hψ, hφ, k, hk⟩ := h
  have hgamma := diagramGamma X.lift X.gl X.ψ₀ X.φπ₀ X.ψE X.μ (block_dual X) hψ hφ k hk
  dsimp only at hgamma
  rw [conjugate_eq] at hgamma
  exact ⟨hgraded, hgamma.1, hgamma.2.2, zpow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)⟩

end Langlands.Endoscopy.CoTempered.MainDiagram
