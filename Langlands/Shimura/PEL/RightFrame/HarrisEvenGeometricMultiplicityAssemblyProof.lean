import Langlands.AbelianScheme.TorsionFiniteEtale
import Langlands.AlgebraicGeometry.Modules.ExplicitPullbackTensorAssociativityProofs
import Langlands.AlgebraicGeometry.Modules.PullbackTensorCompatibilityProofs
import Langlands.AlgebraicGeometry.Modules.PullbackTensorProof
import Langlands.AlgebraicGeometry.Modules.PullbackTensorUnitProofs
import Langlands.AlgebraicGeometry.Modules.TensorMonoidalComparisonProofs
import Langlands.AlgebraicGeometry.Picard.DualAbelianBaseChangeNaturalityProof
import Langlands.AlgebraicGeometry.Picard.FiniteWeilTransitionProof
import Langlands.AlgebraicGeometry.Picard.MumfordBundlePicardZeroProof
import Langlands.AlgebraicGeometry.Picard.PicardZeroUniversalBaseChangeProof
import Langlands.AlgebraicGeometry.Picard.PolarizationBaseChangeProof
import Langlands.AlgebraicGeometry.Picard.RelativeDualSchemeGeometryProof
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalSpectralUniverseLift
import Langlands.Global.RationalProfiniteIntegerComparisonProof
import Langlands.Shimura.PEL.HarrisTaylorCMSmallLevelRigidityProof
import Langlands.Shimura.PEL.RightFrame.HarrisEvenGeometricMultiplicityAssemblyStatement

/-! # Assembly of the geometric endpoint with multiplicity in universe zero -/

noncomputable section

universe uV uW

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame

open _root_.CategoryTheory _root_.Algebra NumberField Langlands.AbelianScheme Langlands.Automorphic
open Langlands.Global Langlands.Scheme.Modules
open scoped NumberField

/-- The division datum, representability, Clozel's transfer and the middle-degree
Galois representation give the geometric endpoint for CM fields in universe zero. -/
theorem harrisEvenGeometricMultiplicityAssembly :
    HarrisEvenGeometricMultiplicityAssemblyStatement.{uV, uW} := by
  intro hDatum hRepresentability hOccurrence hGalois E _ _ _ _ E₀ K₀
    hReal hQuadratic hComplex hComposite hEven r hr c v hRegular hSelfDual hSupercuspidal hSplit ℓ _ ιℓ
  obtain ⟨quadraticEF, cmK₀, quadraticK₀, A, ringA, algebraEA, algebraQA,
    towerQE₀A, towerQEA, finiteA, D, e, C, hDivision, -, -, -, hOtherReal,
    hvSplit, hDivisionAbove, hQuasiSplit, hvAbove, -⟩ :=
    hDatum E E₀ K₀ hQuadratic hComplex hComposite hEven r hr v hSplit
  let v₀ := v.under (𝓞 E₀)
  have q := hRepresentability (L := ↥K₀) (τ₀ := e.comp (algebraMap K₀ E)) D C
    pullbackTensorComparisonIsIso pullbackTensorComposition pullbackTensorUnitCoherence
    explicitPullbackTensorAssociativity tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry
    picardZeroPullback mumfordBundlePicardZero picardZeroUniversalBaseChange
    dualAbelianBaseChangeNaturality polarizationBaseChange relativeFiniteWeilTransition
    rationalProfiniteIntegerAdeleComparison torsionFiniteEtale hDivision
  have hRigid := CMSmallLevelRigidityStatement.rigid D C
    pullbackTensorComparisonIsIso pullbackTensorComposition pullbackTensorUnitCoherence
    explicitPullbackTensorAssociativity tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry
    picardZeroPullback mumfordBundlePicardZero picardZeroUniversalBaseChange
    relativeFiniteWeilTransition rationalProfiniteIntegerAdeleComparison torsionFiniteEtale
    (cmSmallLevelRigidity D C pullbackTensorComparisonIsIso pullbackTensorComposition
      pullbackTensorUnitCoherence explicitPullbackTensorAssociativity
      tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry picardZeroPullback
      mumfordBundlePicardZero picardZeroUniversalBaseChange relativeFiniteWeilTransition
      rationalProfiniteIntegerAdeleComparison torsionFiniteEtale)
  have hSupercuspidalZero : c.HasSupercuspidalComponent.{0, 0} v := by
    obtain ⟨S, P, hc, hP⟩ := hSupercuspidal
    obtain ⟨Q, hQ⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{0, uW} E r S P
    obtain ⟨hIrreducible, -⟩ := id hP
    exact ⟨S, Q, hc, hP.of_isoClass_eq (P.localComponent_isoClass_eq Q v hIrreducible (hQ v).1)⟩
  obtain ⟨K, fieldK, numberFieldK, j, V, groupV, moduleV, πf, W, groupW, moduleW, finiteW,
    ρ, U, hTransfer, hOccurs⟩ :=
    hOccurrence (L := ↥K₀) (τ₀ := e.comp (algebraMap K₀ E)) D C
      pullbackTensorComparisonIsIso pullbackTensorComposition pullbackTensorUnitCoherence
      explicitPullbackTensorAssociativity tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry
      picardZeroPullback mumfordBundlePicardZero picardZeroUniversalBaseChange
      dualAbelianBaseChangeNaturality polarizationBaseChange relativeFiniteWeilTransition
      rationalProfiniteIntegerAdeleComparison torsionFiniteEtale q relativeDualSchemeExistence
      relativeDualSchemeGeometry hRigid hDivision (Or.inr hOtherReal) v₀ hvSplit hDivisionAbove
      hQuasiSplit c v hvAbove hRegular hSelfDual hSupercuspidalZero
  obtain ⟨a, R, ha, hRank, s, ⟨S, P, hc, hSpectrum⟩, hEuler⟩ :=
    hGalois (L := ↥K₀) (τ₀ := e.comp (algebraMap K₀ E)) D C
      pullbackTensorComparisonIsIso pullbackTensorComposition pullbackTensorUnitCoherence
      explicitPullbackTensorAssociativity tensorMonoidalLeftUnitorComparison pullbackTensorSymmetry
      picardZeroPullback mumfordBundlePicardZero picardZeroUniversalBaseChange
      dualAbelianBaseChangeNaturality polarizationBaseChange relativeFiniteWeilTransition
      rationalProfiniteIntegerAdeleComparison torsionFiniteEtale q relativeDualSchemeExistence
      relativeDualSchemeGeometry hRigid hDivision (Or.inr hOtherReal) c j πf ρ U hTransfer
      (fun _ _ => HasDerivedCategory.standard _) (fun _ => HasDerivedCategory.standard _)
      hOccurs ℓ ιℓ
  exact ⟨a, R, ha, hRank, s,
    ⟨S, P.universeLift.{uW}, hc, P.universeLift_spectralSystem.trans hSpectrum⟩, hEuler⟩

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame
