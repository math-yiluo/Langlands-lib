import Langlands.BaseChange.TwistedLeviJacquetMackeyStatement
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Geometric.ProductLeviGeometricLemmaStatement
import Langlands.Representation.Geometric.RefinementSolomonCoefficients

/-! # Source refinements of the relative geometric cells -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric

universe v

variable {E : Type v} [Field E] {n : ℕ} {B : BlockShape n}

/-- A further refinement of a proper source refinement is still proper. -/
def ProperRefinement.further (D : ProperRefinement E B) (Q : BlockRefinement D.1) :
    ProperRefinement E B := by
  have h := Aubert.cuts_subset_flatten D.1 Q
  have hl : B.length < D.1.length := D.2.2
  have hd : 0 < D.1.length := Nat.zero_lt_of_lt hl
  have hf := CuspidalSupport.length_pos_of_pos (D.1.flatten Q) (hd.trans_le D.1.length_le)
  have hle : D.1.length ≤ (D.1.flatten Q).length := by
    have hc := Nat.add_le_add_right (Finset.card_le_card h) 1
    rwa [D.1.cuts_card, (D.1.flatten Q).cuts_card,
      Nat.sub_add_cancel hd, Nat.sub_add_cancel hf] at hc
  exact ⟨D.1.flatten Q, (Aubert.parabolic_le_of_cuts_subset h).trans D.2.1,
    hl.trans_le hle⟩

/-- The parabolic of a further refinement lies in the source parabolic. -/
theorem ProperRefinement.further_le (D : ProperRefinement E B) (Q : BlockRefinement D.1) :
    (D.further Q).1.parabolic E ≤ D.1.parabolic E :=
  Aubert.parabolic_le_of_cuts_subset (Aubert.cuts_subset_flatten D.1 Q)

/-- A source refinement is either the original source or contributes at a strictly
greater block length. -/
theorem ProperRefinement.further_eq_or_length_lt (D : ProperRefinement E B)
    (Q : BlockRefinement D.1) :
    D.further Q = D ∨ D.1.length < (D.further Q).1.length := by
  have h := Aubert.cuts_subset_flatten D.1 Q
  by_cases he : D.1.cuts = (D.1.flatten Q).cuts
  · exact Or.inl (Subtype.ext (BlockShape.cuts_injective he.symm))
  · apply Or.inr
    have hs : D.1.cuts < (D.1.flatten Q).cuts := lt_of_le_of_ne h he
    have hc := Finset.card_lt_card hs
    rw [D.1.cuts_card, (D.1.flatten Q).cuts_card] at hc
    change D.1.length < (D.1.flatten Q).length
    omega

/-- The identity permutation belongs to the relative minimal representatives. -/
def blockMinimalRepresentativeOne (B : BlockShape n) (Q S : BlockRefinement B) :
    BlockMinimalRepresentatives B Q S :=
  ⟨⟨1, (⟨fun i => index_strictMono (B.flatten Q) i,
    fun i => index_strictMono (B.flatten S) i⟩ : IsMinimalRepresentative _ _ 1)⟩,
    (blockWeyl B).one_mem⟩

/-- In the diagonal case the identity cell has the whole source Levi as its intersection. -/
theorem flatten_eq_of_identityIntersection (D : BlockShape n) (Q : BlockRefinement D)
    (hQ : IsIntersectionRefinement (F := E) D D 1 Q) :
    D.flatten Q = D := by
  apply blockWeyl_injective
  rw [blockWeyl_flatten_eq_intersection E D D 1 Q hQ.2.1]
  ext w
  change (w ∈ blockWeyl D ∧ 1 * w * (1 : Equiv.Perm (Fin n))⁻¹ ∈ blockWeyl D) ↔ _
  simp

end Langlands.BaseChange.TwistedLeviPaleyWiener
