import Langlands.Representation.Aubert.LocalFieldGradedInductionRing
import Langlands.AllFieldBZ.Representation.Derivative.OrderedCuspidalProductNondegeneracyProof
import Langlands.AllFieldBZ.Representation.Induction.SingleBlock

/-! The graded class of an actual ordered normalized product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

namespace Langlands.Aubert.LocalFieldGraded

open _root_.CategoryTheory
open GeneralLinear SmoothRep SmoothRep.FiniteLengthGrothendieckGroup
open AllFieldBZ.LocalFieldPackage.TopologicalData
open AllFieldBZ.Derivative (generalLinearRankCast)
open AllFieldBZ.Derivative.OrderedCuspidalProductNondegeneracy (headTailBridge)

universe uF uV uM

variable {K : AllFieldBZ.LocalFieldPackage.{uF}} (T : K.TopologicalData)

private theorem class_of_rankCast_iso {a b : ℕ} (e : a = b) :
    letI := T.topology
    ∀ (X : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear a K.Carrier))
      (Y : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear b K.Carrier))
      (hX : X.HasFiniteLength) (hY : Y.HasFiniteLength),
      (Y ≅ (generalLinearRankCast T e).obj X) →
      inclusion T b (ofRepresentation Y hY) = inclusion T a (ofRepresentation X hX) := by
  let := T.topology
  subst b
  intro X Y hX hY iso
  exact congrArg (inclusion T a) (ofRepresentation_eq_of_equiv hY hX (equivOfIso iso))

private theorem reindex_rank_inverse {a b : ℕ} (e : a = b) :
    (GeneralLinear.reindex (R := K.Carrier) (finCongr e)).symm =
      GeneralLinear.reindex (R := K.Carrier) (finCongr e.symm) := by
  subst b
  rw [GeneralLinear.reindex_finCongr_rfl, MulEquiv.refl_symm]

private theorem prod_split {M : Type uM} [CommMonoid M] {n k : ℕ}
    (B : BlockShape n) (h : B.length = k + 2) (f : Fin B.length → M) :
    (∏ i, f i) = f (B.headIndex h) * ∏ i, f (B.tailIndex h i) := by
  calc
    (∏ i, f i) = ∏ i : Fin (k + 2), f (Fin.cast h.symm i) :=
      (Equiv.prod_comp (finCongr h.symm) f).symm
    _ = _ := Fin.prod_univ_succ _

private theorem class_of_positive_length (k : ℕ) :
    letI := T.topology
    letI := inductionRing.{uF, uV} T
    ∀ {n : ℕ} (B : BlockShape n) (_hB : B.length = k + 1)
      (A : ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) K.Carrier))
      (hA : ∀ i, (A i).IsIrreducible)
      (hI : ((T.normalizedProductInductionFunctor B).obj A).HasFiniteLength),
      inclusion T n (ofRepresentation ((T.normalizedProductInductionFunctor B).obj A) hI) =
        ∏ i, inclusion T (B.size i) (ofRepresentation (A i) (hasFiniteLength_of_isIrreducible (hA i))) := by
  let := T.topology
  let := inductionRing.{uF, uV} T
  induction k with
  | zero =>
      intro n B hB A hA hI
      let i : Fin B.length := Fin.cast hB.symm 0
      have : Subsingleton (Fin B.length) :=
        ⟨fun a b => Fin.ext (by have ha := a.isLt; have hb := b.isLt; omega)⟩
      have hsz := B.singleBlock_size hB i
      have hAi := hasFiniteLength_of_isIrreducible (hA i)
      let e := T.singleBlockNormalizedProductEquiv B hB
        (fun j => (A j).representation) (fun j => (A j).isSmooth) i
      have e' : (T.normalizedProductInduced B (fun j => (A j).representation)).Equiv
          ((A i).representation.comp (reindex (R := K.Carrier) (finCongr hsz.symm)).toMonoidHom) := by
        rw [← reindex_rank_inverse hsz]
        exact e
      calc
        _ = inclusion T (B.size i) (ofRepresentation (A i) hAi) :=
          inclusion_eq_of_rank_equiv T hsz.symm _ _ hI hAi e'
        _ = _ := (Fintype.prod_subsingleton (fun j => inclusion T (B.size j)
          (ofRepresentation (A j) (hasFiniteLength_of_isIrreducible (hA j)))) i).symm
  | succ k ih =>
      intro n B hB A hA hI
      have h : B.length = k + 2 := hB
      let a := B.headRank h
      let b := B.tailRank h
      let X := A (B.headIndex h)
      let X' := SmoothRep.universeLift.{uF} X
      let C := B.tailShape h
      let A' (i : Fin (k + 1)) := A (B.tailIndex h i)
      let Y := (T.normalizedProductInductionFunctor C).obj A'
      have hX := hasFiniteLength_of_isIrreducible (hA (B.headIndex h))
      have hX' := hasFiniteLength_of_isIrreducible
        ((SmoothRep.isIrreducible_universeLift_iff X).mpr (hA (B.headIndex h)))
      have hY : Y.HasFiniteLength :=
        AllFieldBZ.Classification.irreducibleProductFiniteLength.{uF, max uF uV} K T
          b (B.tailRank_pos h) C A' (fun i => hA (B.tailIndex h i))
      let w := localFieldBinaryProductExactLength.{uF, uV}
      let Q := (T.binaryNormalizedProductFunctor a b).obj (X', Y)
      have hQ : Q.HasFiniteLength := (w K.Carrier T a b).1 X' Y hX' hY
      have hclasses := binaryProduct_objects T w a b ⟨X', hX'⟩ ⟨Y, hY⟩
      calc
        _ = inclusion T (a + b) (ofRepresentation Q hQ) :=
          class_of_rankCast_iso T (B.headRank_add_tailRank h) Q _ hQ hI (headTailBridge T B h A)
        _ = inclusion T a (ofRepresentation X' hX') * inclusion T b (ofRepresentation Y hY) := by
          change _ = multiplication T w (inclusion T a (ofRepresentation X' hX'))
            (inclusion T b (ofRepresentation Y hY))
          rw [multiplication_homogeneous]
          exact congrArg (inclusion T (a + b)) hclasses.symm
        _ = (∏ i, inclusion T (B.size i)
            (ofRepresentation (A i) (hasFiniteLength_of_isIrreducible (hA i)))) := by
          have hhead : inclusion T a (ofRepresentation X' hX') =
              inclusion T (B.size (B.headIndex h)) (ofRepresentation X hX) :=
            congrArg (inclusion T a)
              (ofRepresentation_eq_of_equiv hX' hX (SmoothRep.universeLiftEquiv X).symm)
          have htail := ih C rfl A' (fun i => hA (B.tailIndex h i)) hY
          refine (congrArg₂ (· * ·) hhead htail).trans ?_
          exact (prod_split B h (fun i => inclusion T (B.size i)
            (ofRepresentation (A i) (hasFiniteLength_of_isIrreducible (hA i))))).symm

/-- The graded class of an ordered normalized product of irreducibles of
positive total rank equals the product of the classes of the factors. -/
theorem orderedProduct_class {n : ℕ} (hn : 0 < n) (B : BlockShape n) :
    letI := T.topology
    letI := inductionRing.{uF, uV} T
    ∀ (A : ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (B.size i) K.Carrier))
      (hA : ∀ i, (A i).IsIrreducible)
      (hI : ((T.normalizedProductInductionFunctor B).obj A).HasFiniteLength),
      inclusion T n (ofRepresentation ((T.normalizedProductInductionFunctor B).obj A) hI) =
        ∏ i, inclusion T (B.size i) (ofRepresentation (A i) (hasFiniteLength_of_isIrreducible (hA i))) := by
  let := T.topology
  let := inductionRing.{uF, uV} T
  have h0 : B.length ≠ 0 := by
    intro h
    have hs := B.sum_eq
    rw [← hs] at hn
    have : IsEmpty (Fin B.length) := by rw [h]; infer_instance
    simp at hn
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  exact class_of_positive_length T k B hk

end Langlands.Aubert.LocalFieldGraded
