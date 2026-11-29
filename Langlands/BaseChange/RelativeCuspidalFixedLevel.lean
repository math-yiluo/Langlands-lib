import Langlands.BaseChange.RelativeCuspidalSupport
import Langlands.BaseChange.RelativeInducedBlockFixedLevel

/-! # Fixed levels for the supercuspidal factors of a relative induction -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric CuspidalSupport
open WeylBranchPieces (IsSubquotient)

universe v z w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)
  {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)

set_option backward.isDefEq.respectTransparency.types false

/-- A visible subquotient of a relative cuspidal induction gives fixed vectors
at uniform levels in each supercuspidal factor of its normalized model. -/
def RelativeCuspidalFixedLevelStatement : Prop :=
  letI := T.topology
  letI := T.leviTopologicalGroup B
  0 < n →
  ∀ (K : OpenSubgroup (B.Levi E.Carrier)), IsCompact (K : Set (B.Levi E.Carrier)) →
    ∃ J : ∀ i j, OpenSubgroup (GeneralLinear ((S i).size j) E.Carrier),
      (∀ i j, IsCompact (J i j : Set (GeneralLinear ((S i).size j) E.Carrier))) ∧
      ∀ (X : Type z) [AddCommGroup X] [Module ℂ X]
        (ξ : Representation ℂ ((B.flatten S).Levi E.Carrier) X),
        ξ.IsIrreducible → IsLeviCuspidal (B.flatten S) ξ →
        ∀ (V : Type w) [AddCommGroup V] [Module ℂ V]
          (π : Representation ℂ (B.Levi E.Carrier) V), IsSmooth π →
          IsSubquotient (Induction.smoothInduced (relParabolic E.Carrier B (B.flatten S))
            (ξ.comp (relProjection E.Carrier B (B.flatten S)))) π →
          fixedVectors π K.toSubgroup ≠ ⊥ →
          ∃ C : ∀ i j, SupercuspidalRep.{v,z} (F := E.Carrier) (n := (S i).size j),
            (∀ i j, fixedVectors (C i j).obj.representation (J i j).toSubgroup ≠ ⊥) ∧
            Nonempty ((Induction.smoothInduced (relParabolic E.Carrier B (B.flatten S))
              (ξ.comp (relProjection E.Carrier B (B.flatten S)))).Equiv
                (FiniteTensor.external fun i =>
                  ((T.normalizedProductInductionFunctor (S i)).obj
                    (fun j => (C i j).obj)).representation))

set_option maxHeartbeats 1000000 in
theorem relativeCuspidalFixedLevel : RelativeCuspidalFixedLevelStatement.{v,z,w} T B S := by
  let := T.topology
  let := T.leviTopologicalGroup B
  intro hn K hK
  obtain ⟨J, hJ, hdetect⟩ := relativeInducedBlockFixedLevel.{v,z,w} T B S K hK
  refine ⟨J, hJ, ?_⟩
  intro X _ _ ξ hξ hc V _ _ π hπ hsub hfix
  obtain ⟨C, ⟨e⟩⟩ := relativeCuspidalInductionBlockProducts T B S hn ξ hξ hc
  exact ⟨C, hdetect (fun i j => (C i j).obj) V π hπ
    (IsSubquotient.of_equiv_left e.symm hsub) hfix, ⟨e⟩⟩

end Langlands.BaseChange.TwistedLeviPaleyWiener
