import Langlands.Endoscopy.ECR.LossComponent
import Langlands.Representation.Aubert.QuasicuspidalCutSupport
import Langlands.Representation.Classification.TwoSupercuspidalPartialDerivatives
import Langlands.Representation.Induction.BinaryTwoBlockIso
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof

/-! # Conservation of support on two-block Jacquet constituents -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SupportGrading Aubert.QuasicuspidalCutSupport PadicField.TopologicalData
open GeneralLinear Classification SmoothRep
universe v w

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)


set_option maxHeartbeats 750000 in
/-- Every irreducible constituent after Jacquet and reinduction has the
same supercuspidal support as the original irreducible. -/
theorem support_induce_jacquet {n : ℕ} (hn : 0 < n) (C : BlockShape n) :
    letI := T.topology
    ∀ (Z D : SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)), Z.IsIrreducible → D.IsIrreducible →
      IsSubquotient D ((T.normalizedParabolicInductionFunctor C).obj
        ((T.normalizedJacquetFunctor C).obj Z)) →
      (T.supercuspidalSupport Z : Multiset T.CuspidalDatum.{max v w,v}) = T.supercuspidalSupport D := by
  let := T.topology
  intro Z D hZ hD hsub
  obtain ⟨k, ρ, hρ, hsum, A, hA, _, hZsub⟩ :=
    isSupercuspidalSupport_supercuspidalSupport' Z hZ
  let B := T.cuspidalShape ρ hsum
  have hc := CuspidalSupport.glCuspidalTensor p E T n hn B A
  have hs := inductionJacquet_constituentSupport E T B C hn _
    (hasFiniteLength_of_isIrreducible hc.1) hc.2.2 Z hZsub D hD hsub
  exact (supercuspidalSupport_eq hD ⟨k,ρ,hρ,hsum,A,hA,hD,hs⟩).symm

variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)

/-- Occurrence of the ordered tensor of `X` and `Y` as an actual subquotient
of the normalized Jacquet module for the positive cut `(a,b)`. -/
def CutPair (Z : letI := T.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier))
    (X : letI := T.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier))
    (Y : letI := T.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear b E.Carrier)) : Prop :=
  letI := T.topology
  IsSubquotient (FiniteTensor.externalSmoothObject (twoBlockFactors ha hb X Y))
    ((T.normalizedJacquetFunctor (Shahidi.twoBlocks a b ha hb)).obj Z)

set_option maxHeartbeats 800000 in
theorem CutPair.support : letI := T.topology
    ∀ {Z : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier)}
      {X : SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier)}
      {Y : SmoothRep.{0,v,max v w} ℂ (GeneralLinear b E.Carrier)},
      CutPair T ha hb Z X Y →
      Z.IsIrreducible → X.IsIrreducible → Y.IsIrreducible →
      (T.supercuspidalSupport Z : Multiset T.CuspidalDatum.{max v w,v}) =
        T.supercuspidalSupport X + T.supercuspidalSupport Y := by
  let := T.topology
  intro Z X Y h hZ hX hY
  have hx : Nontrivial X := CuspidalSupport.nontrivial_of_isIrreducible X.representation (hρ := hX)
  have hy : Nontrivial Y := CuspidalSupport.nontrivial_of_isIrreducible Y.representation (hρ := hY)
  let P := (T.binaryNormalizedProductFunctor a b).obj (X,Y)
  have hP : Nontrivial P := Derivative.ProductVanishing.nontrivial_binary T (X,Y)
  have hPL : P.HasFiniteLength := binaryProduct_preservesFiniteLength E T a b X Y
    (hasFiniteLength_of_isIrreducible hX) (hasFiniteLength_of_isIrreducible hY)
  obtain ⟨D,hD,hsub⟩ := SmoothRep.exists_irreducible_subquotient P hPL
  have ind := normalizedInduction_subquotient E T (Shahidi.twoBlocks a b ha hb) h
  have hsub' := hsub.of_iso_right (T.binaryNormalizedProductTwoBlockIso ha hb X Y)
  exact (support_induce_jacquet T (Nat.add_pos_left ha b) (Shahidi.twoBlocks a b ha hb)
    Z D hZ hD (smoothSubquotientTransitivity ℂ _ _ _ D hsub' ind)).trans
    (supercuspidalSupport_eq hD (binaryProductConstituentSupport
      (isSupercuspidalSupport_supercuspidalSupport' X hX)
      (isSupercuspidalSupport_supercuspidalSupport' Y hY) hD hsub))

theorem supportDegree_eq_single (s : Multiset T.CuspidalDatum.{w,v}) (ρ : T.CuspidalDatum.{w,v}) :
    supportDegree T s = Finsupp.single ρ 1 ↔ s = {ρ} := by
  constructor
  · intro h
    let f : (T.CuspidalDatum.{w,v} →₀ ℤ) →+ ℤ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id ℤ)
    have hf (x : T.CuspidalDatum.{w,v}) : f (Finsupp.single x 1) = 1 :=
      Finsupp.liftAddHom_apply_single _ _ _
    have ht (t : Multiset T.CuspidalDatum.{w,v}) : f (supportDegree T t) = t.card := by
      induction t using Multiset.induction_on with
      | empty => simp
      | cons x t ih =>
        rw [← Multiset.singleton_add,supportDegree_add,map_add,supportDegree_singleton,hf,ih]
        simp [add_comm]
    have hs := ht s
    rw [h,hf] at hs
    obtain ⟨x,rfl⟩ := Multiset.card_eq_one.mp (show s.card = 1 by omega)
    rw [supportDegree_singleton] at h
    rw [Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) h]
  · rintro rfl
    exact supportDegree_singleton _

variable (hx : BinaryProductExactnessStatement.{v,w} E T) (hl : GradedInductionRingLawsStatement E T hx)

open scoped Classical in
theorem CutPair.lossPart_eq (ρ : T.CuspidalDatum.{max v w,v}) : letI := T.topology
    ∀ {Z : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (a+b) E.Carrier)}
      {X : SmoothRep.{0,v,max v w} ℂ (GeneralLinear a E.Carrier)}
      {Y : SmoothRep.{0,v,max v w} ℂ (GeneralLinear b E.Carrier)},
      CutPair T ha hb Z X Y →
      Z.IsIrreducible → X.IsIrreducible → Y.IsIrreducible → ∀ hL,
      lossPart E T hx hl (supportDegree T (T.supercuspidalSupport Z)) ρ
        (gradedInclusion E T a (finiteLengthClass a E.Carrier X hL)) =
      if T.supercuspidalSupport Y = {ρ} then
        gradedInclusion E T a (finiteLengthClass a E.Carrier X hL) else 0 := by
  let := T.topology
  intro Z X Y h hZ hX hY hL
  rw [lossPart_irreducible E T hx hl _ ρ X hX,h.support T ha hb hZ hX hY,
    supportDegree_add,neg_add_cancel_left]
  simp only [supportDegree_eq_single]

end Langlands.Endoscopy.ECR.SymmetricBlocks
