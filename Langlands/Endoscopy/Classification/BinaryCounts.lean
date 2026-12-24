import Langlands.Endoscopy.Classification.BinaryRay

/-! # The count of occurrences in the split binary case -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Langlands.Aubert.Twisted
universe u v w i g r o a

/-- The identity trace bounds the number of occurrences. At the bound,
the determinant action separates the labels. -/
def BinaryCountsStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (L : LocalSystem.{u,v,w,i,g,r,o,a} (localWeilGroup F)) (e : ReciprocityCandidate F)
    (ψ : (binaryIndex F).Param),
    let B := L.table none
    let x := (binaryIndex F).key ψ
    let H := B.group x
    ∀ D : IndexTwo H.identity.toSubgroup, (∀ t, D.conjugation t = t⁻¹) →
      (L.transfer none).ECR1 x → L.BinaryRay F e ψ →
        (Fintype.card (B.packet x).Occ = 1 ∨ Fintype.card (B.packet x).Occ = 2) ∧
        (B.EvenAction x → (B.packet x).MultiplicityFree)

end Langlands.Endoscopy.Classification
