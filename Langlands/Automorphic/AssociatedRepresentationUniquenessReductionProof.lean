import Langlands.Automorphic.AssociatedRepresentationUniquenessReductionStatement
import Langlands.Automorphic.AssociatedPresentationSpectrum

/-! # Proof of uniqueness of the Weil side of a weak association from weak-equivalence
rigidity -/

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

universe u uV uW uP uQ

/-- Transport the second association to a presentation witnessing the first one; the two
representations are then weakly associated with one spectral system, hence weakly
equivalent, and the rigidity makes them equivalent. -/
theorem associatedRepresentationUniquenessReduction :
    AssociatedRepresentationUniquenessReductionStatement.{u, uV, uW, uP, uQ} := by
  intro hRigid c hc F E _ _ _ _ _ _ _ r π S S' hS hS' h h'
  obtain ⟨T, rfl⟩ := π.exists_representative
  obtain ⟨P, hP⟩ := (isWeaklyAssociatedClass_isoClass_iff S T).mp h
  have hP' := h'.presentation P
  exact hRigid c hc F E S S' hP.1 hP'.1 hS hS'
    (IsWeaklyEquivalent.of_isWeaklyAssociated hP hP')

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
