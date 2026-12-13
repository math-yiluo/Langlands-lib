import Langlands.Shimura.Unitary.HarrisClozelLocalAssociationStatement
import Langlands.Shimura.Unitary.HarrisClozelRegularNormRealizationProof
import Langlands.Shimura.Unitary.HarrisClozelAssociationNeighborhood

noncomputable section
set_option autoImplicit false
namespace Langlands.Shimura.ClozelPadicPlace
open AlgebraInvolution

/-- Small-support local association for the quasi-split unitary group at a regular norm. -/
theorem harrisClozelLocalAssociation : HarrisClozelLocalAssociationStatement := by
  intro k _ _ _ _ _ E _ _ _ _ _ _ _ hdim c hc hne n
  have := LocalFieldTopology.generalLinear_t2Space E n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μG _ μU _ x₀ hx
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let σ := quasiSplitInvolution n c hc
  let : IsModuleTopology k (Matrix (Fin n) (Fin n) E) :=
    inferInstanceAs (IsModuleTopology k (Fin n → Fin n → E))
  have h : Continuous σ.linear := IsModuleTopology.continuous_of_linearMap σ.linear
  have ht : Continuous σ.inverseUnits :=
    Units.continuous_iff.2 ⟨h.comp Units.continuous_coe_inv, h.comp Units.continuous_val⟩
  obtain ⟨a, ha⟩ := harrisClozelRegularNormRealization k E hdim c hc hne n x₀ hx
  obtain ⟨w, hw⟩ := isConj_iff.mp ha
  apply RegularSlice.association_of_unitary_conjugate ht μG μU x₀ w⁻¹ hx
  rw [inv_inv, hw]
  exact a.property

end Langlands.Shimura.ClozelPadicPlace
