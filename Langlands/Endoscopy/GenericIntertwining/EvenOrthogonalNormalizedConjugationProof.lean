import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasureStatement
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurMeasureTransportProof
import Langlands.Endoscopy.GenericIntertwining.ConjugateComparison
import Langlands.Endoscopy.GenericIntertwining.NormalizingFactorTransport
import Langlands.Representation.Plancherel.StandardIntertwiningIntegral
import Langlands.Endoscopy.GenericIntertwining.ProjectionValuationCompact
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalParabolicsFinite
import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellProof
import Langlands.Endoscopy.Tempered.EvenLeviTopologyProof

/-! # Conjugation of Arthur's normalized operators for quasi-split `SO_{2m+2}` -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w y

attribute [local instance] SplitBC.padic_charZero

/-- `EvenOrthogonalNormalizedConjugationStatement` follows from the transport of Arthur's
measures under conjugation by Tits-pinned lifts. -/
theorem evenOrthogonalNormalizedConjugation_of_transport
    (hT : EvenOrthogonalArthurMeasureTransportStatement.{u, w}) :
    EvenOrthogonalNormalizedConjugationStatement.{u, v, w, y} := by
  intro p _ F m d s t ψ μF E C L _ _ _ ρ hρ wt pair cont a x K V _ _ π J J' z₀ hread hsplit
    hKc hKo hx hG hadm _ hm hr hm' hr'
  refine SameLeviFamily.conjugates_normalizedValue_of_realizesOn
    (mD := fun _ _ => borel _) (bD := fun _ _ => @BorelSpace.mk _ _ (borel _) rfl)
    (mE := fun _ _ => borel _) (bE := fun _ _ => @BorelSpace.mk _ _ (borel _) rfl)
    (evenOrthogonal_parabolicsWithLevi_finite F t) hx hKo hG ?_ ?_ ?_
    (fun _ _ h => h.mem_parabolicsWithLevi_iff _)
    (fun Q _ => ⟨x.push Q, x.transports_push Q⟩)
    (fun Q₁ _ => ⟨x.pull Q₁, x.transports_pull Q₁⟩)
    (hT F m d μF L ρ hρ s t a x hread) hm hr hm' hr' _ _ ?_ z₀
  · exact parabolicsWithLevi_valuation_projection_eq_one
      (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
      (EvenOrthogonal.MatrixModel.standardParabolic F s).M (evenOrthogonalBlockValuation F s)
      (continuous_evenOrthogonalBlockValuation F s)
      (fun e => ⟨EvenOrthogonal.MatrixModel.isClosed_standardParabolic F e,
        EvenOrthogonal.MatrixModel.continuous_standardParabolic_projection F e⟩) hKc
  · exact isSmooth_comp x.levi.symm.toMonoidHom x.levi.symm.continuous hadm.1
  · exact Langlands.Plancherel.StandardIntertwining.compactCofinal
      (Tempered.EvenLeviTopology.isClosed_levi F t)
  · intro z Q _ Q' _ Q₁ Q₁' h h'
    exact normalizingFactor_frameWeightData_transport _ _ _ _ x a
      (Even.Geometry.faithful (m := m) hρ) (by simp [Signed.valid]) hread hsplit C wt pair cont z
      h h'

/-- Proof of `EvenOrthogonalNormalizedConjugationStatement`. -/
theorem evenOrthogonalNormalizedConjugation :
    EvenOrthogonalNormalizedConjugationStatement.{u, v, w, y} :=
  evenOrthogonalNormalizedConjugation_of_transport evenOrthogonalArthurMeasureTransport.{u, w}

end Langlands.Endoscopy.GenericIntertwining
