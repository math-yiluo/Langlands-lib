import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalSpectralUniverseLift
import Langlands.Shimura.PEL.RightFrame.HarrisCohomologicalTransferGaloisStatement

/-! # Assembly of the geometric endpoint from automorphic occurrence -/

noncomputable section

universe uV uW

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open NumberField Langlands.Automorphic Langlands.Global
open scoped NumberField

/-- Assemble the geometric endpoint for CM fields in universe zero from the
one-place datum and a cohomological automorphic transfer with its Galois representation. -/
theorem harrisEvenGeometricMultiplicityPurityAssembly :
    HarrisEvenGeometricMultiplicityPurityAssemblyStatement.{uV, uW} := by
  intro hDatum hOccurrence hGalois E _ _ _ _ E₀ K₀
    hReal hQuadratic hComplex hComposite hEven r hr c v hRegular hSelfDual hSupercuspidal hSplit ℓ _ ιℓ
  obtain ⟨quadraticEF, cmK₀, quadraticK₀, A, ringA, algebraEA, algebraQA,
    towerQE₀A, towerQEA, finiteA, D, e, C, hDivision, -, -, -, hOtherReal,
    hvSplit, hDivisionAbove, hQuasiSplit, hvAbove, -⟩ :=
    hDatum E E₀ K₀ hQuadratic hComplex hComposite hEven r hr v hSplit
  let v₀ := v.under (𝓞 E₀)
  have hSupercuspidalZero : c.HasSupercuspidalComponent.{0, 0} v := by
    obtain ⟨S, P, hc, hP⟩ := hSupercuspidal
    obtain ⟨Q, hQ⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{0, uW} E r S P
    obtain ⟨hIrreducible, -⟩ := id hP
    exact ⟨S, Q, hc, hP.of_isoClass_eq (P.localComponent_isoClass_eq Q v hIrreducible (hQ v).1)⟩
  obtain ⟨K, fieldK, numberFieldK, j, V, groupV, moduleV, πf, W, groupW, moduleW, finiteW,
    ρ, U, hTransfer, hFixed, hCohomological⟩ :=
    hOccurrence (L := ↥K₀) (τ₀ := e.comp (algebraMap K₀ E)) D C
      hDivision (Or.inr hOtherReal) v₀ hvSplit hDivisionAbove
      hQuasiSplit c v hvAbove hRegular hSelfDual hSupercuspidalZero
  obtain ⟨a, R, ha, hRank, s, ⟨S, P, hc, hSpectrum⟩, hEuler⟩ :=
    hGalois (L := ↥K₀) (τ₀ := e.comp (algebraMap K₀ E)) D C
      hDivision (Or.inr hOtherReal) c j πf ρ U hTransfer hFixed hCohomological ℓ ιℓ
  exact ⟨a, R, ha, hRank, s,
    ⟨S, P.universeLift.{uW}, hc, P.universeLift_spectralSystem.trans hSpectrum⟩, hEuler⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
