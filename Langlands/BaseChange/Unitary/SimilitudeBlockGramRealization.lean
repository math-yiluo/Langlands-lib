import Langlands.BaseChange.Unitary.SimilitudeRegularClasses

/-! # Realization of Gram matrices by block-diagonal frames -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

universe u v r

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- In the ambient matrix unit group, the matrices that preserve each standard block. -/
def ambientStandardLevi (P : StandardLeviShape C.unitary) : Subgroup C.H :=
  (Subgroup.pi Set.univ (fun w => (P.blocks w).leviSubgroup (C.unitary.B w))).comap
    MulEquiv.piUnits.toMonoidHom

/-- A block-diagonal Gram matrix in the ambient congruence class of the standard form
is the Gram matrix of a block-diagonal change of basis. -/
def SimilitudeBlockGramRealization : Prop :=
  ∀ (P : StandardLeviShape C.unitary) (h : C.H), C.frameGram h ∈ C.ambientStandardLevi P →
    ∃ k ∈ C.ambientStandardLevi P, C.frameGram k = C.frameGram h

end Langlands.BaseChange.Unitary.SimilitudeModel
