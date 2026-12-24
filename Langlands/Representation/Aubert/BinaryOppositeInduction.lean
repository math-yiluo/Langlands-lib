import Langlands.Representation.Induction.OppositeProductReversalProof
import Langlands.Representation.Induction.BinaryTwoBlockIso
import Langlands.Representation.Derivative.BinaryTensorInducedQuotient
import Langlands.Group.GL.SingleBlock

/-! # Opposite induction and the binary product in reversed order -/

noncomputable section
open CategoryTheory
namespace Langlands.Aubert.ActualCutComplex
open GeneralLinear SmoothRep Derivative
universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)

private theorem cast_product {m n : ℕ} (h : m = n)
    {S : BlockShape m} {T : BlockShape n} (hst : S.rankCast h = T)
    (X : letI := D.topology
      ∀ i, SmoothRep.{0,u,v} ℂ (GeneralLinear (S.size i) E.Carrier))
    (Y : letI := D.topology
      ∀ i, SmoothRep.{0,u,v} ℂ (GeneralLinear (T.size i) E.Carrier))
    (hXY : HEq X Y) : letI := D.topology
    (generalLinearRankCast D h).obj ((D.normalizedProductInductionFunctor S).obj X) =
      (D.normalizedProductInductionFunctor T).obj Y := by
  subst n
  change S = T at hst
  subst T
  cases hXY
  rfl

set_option maxHeartbeats 2500000 in
/-- The normalized induction from the lower two-block parabolic of the
ordered external tensor agrees with the upper product of the reversed pair. -/
theorem opposite_binary {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    letI := D.topology
    ∀ (A : SmoothRep.{0,u,v} ℂ (GeneralLinear a E.Carrier))
      (B : SmoothRep.{0,u,v} ℂ (GeneralLinear b E.Carrier)),
    Nonempty (((D.normalizedOppositeParabolicInductionFunctor (Shahidi.twoBlocks a b ha hb)).obj
      (binaryLeviTensor D ha hb A B)).representation.Equiv
      ((generalLinearRankCast D (Nat.add_comm b a)).obj
        ((D.binaryNormalizedProductFunctor b a).obj (B,A))).representation) := by
  let := D.topology
  intro A B
  let S := Shahidi.twoBlocks a b ha hb
  let T := Shahidi.twoBlocks b a hb ha
  let X : ∀ i, SmoothRep.{0,u,v} ℂ (GeneralLinear (S.size i) E.Carrier) :=
    Fin.cases A (Fin.cases B finZeroElim)
  let Y : ∀ i, SmoothRep.{0,u,v} ℂ (GeneralLinear (T.size i) E.Carrier) :=
    Fin.cases B (Fin.cases A finZeroElim)
  have h : T.rankCast (Nat.add_comm b a) = S.reverse := by
    unfold T S BlockShape.rankCast Shahidi.twoBlocks BlockShape.reverse
    congr 1
    funext i
    fin_cases i <;> rfl
  have e := cast_product D (Nat.add_comm b a) h Y (fun i => X i.rev)
    (Function.hfunext rfl fun i i' hi => by cases hi; fin_cases i <;> rfl)
  obtain ⟨f, _, _⟩ := glOppositeProductReversal p E D (a+b) S (fun i => (X i : Type v))
    (fun i => (X i).representation) (fun i => (X i).property)
  let c := (generalLinearRankCast D (Nat.add_comm b a)).mapIso
    (D.binaryNormalizedProductTwoBlockIso hb ha B A)
  exact ⟨f.trans (equivOfIso ((eqToIso e.symm) ≪≫ c.symm))⟩

/-- A choice of the reversal equivalence for the lower two-block parabolic. -/
def oppositeBinaryEquiv {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    letI := D.topology
    ∀ (A : SmoothRep.{0,u,v} ℂ (GeneralLinear a E.Carrier))
      (B : SmoothRep.{0,u,v} ℂ (GeneralLinear b E.Carrier)),
    ((D.normalizedOppositeParabolicInductionFunctor (Shahidi.twoBlocks a b ha hb)).obj
      (binaryLeviTensor D ha hb A B)).representation.Equiv
      ((generalLinearRankCast D (Nat.add_comm b a)).obj
        ((D.binaryNormalizedProductFunctor b a).obj (B,A))).representation := by
  let := D.topology
  exact fun A B => Classical.choice (opposite_binary D ha hb A B)

end Langlands.Aubert.ActualCutComplex
