import Langlands.BaseChange.RelativeCuspidalInduction
import Langlands.Representation.Classification.A6iiGeometric
import Langlands.Representation.CuspidalSupport.IrreducibleLeviAdmissibilityProof
import Langlands.Representation.Geometric.ProductLeviSupportCut

/-! # Cuspidal induction witnesses on a product Levi -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear Geometric CuspidalSupport

universe v z

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{v} p} (T : F.TopologicalData)
  {n : ℕ} (B : BlockShape n)

/-- An irreducible smooth representation of the coarse Levi is a subquotient
of an unnormalized relative induction of an irreducible cuspidal representation
on a refining Levi. -/
def RelativeCuspidalEmbeddingStatement : Prop :=
  letI := T.topology
  letI := T.leviTopologicalGroup B
  ∀ (V : Type z) [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (B.Levi F.Carrier) V), IsSmooth π → π.IsIrreducible →
    ∃ (C : BlockShape n), C.parabolic F.Carrier ≤ B.parabolic F.Carrier ∧
      ∃ (X : Type z) (xAdd : AddCommGroup X),
        letI := xAdd
        ∃ (xMod : Module ℂ X),
          letI := xMod
          ∃ (ξ : Representation ℂ (C.Levi F.Carrier) X),
            ξ.IsIrreducible ∧ IsLeviCuspidal C ξ ∧
              WeylBranchPieces.IsSubquotient
                (Induction.smoothInduced (relParabolic F.Carrier B C)
                  (ξ.comp (relProjection F.Carrier B C))) π

set_option maxHeartbeats 500000 in
theorem relativeCuspidalEmbedding : RelativeCuspidalEmbeddingStatement.{v,z} T B := by
  let := T.topology
  let := T.leviTopologicalGroup B
  intro V _ _ π hπs hπ
  obtain ⟨S, A, hA, hAq, j, hj⟩ :=
    normalizedRefinedQuasicuspidalEmbedding.{v,z} F T n B (SmoothRep.of π hπs) hπ
  let χ := relativeLeviHalfModulus T B S
  have hAc : IsLeviCuspidal (B.flatten S) A.representation :=
    ⟨irreducibleLeviAdmissibility F T n (B.flatten S) A hA, hAq⟩
  let ξ := twist χ A.representation
  let e := relativeInductionHalfTwistEquiv T B S A.representation
  refine ⟨B.flatten S, flattenedParabolic_le F.Carrier B S, A, inferInstance, inferInstance, ξ,
    (isIrreducible_twist_iff χ A.representation).mpr hA,
    (isLeviCuspidal_relativeHalfTwist_iff T B S A.representation χ rfl).mpr hAc, ?_⟩
  exact WeylBranchPieces.IsSubquotient.of_equiv_left e
    (Classification.A6ii.isSubquotient_of_injective j hj)

end Langlands.BaseChange.TwistedLeviPaleyWiener
