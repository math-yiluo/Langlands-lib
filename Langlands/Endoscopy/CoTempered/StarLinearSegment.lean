import Langlands.Representation.Classification.SegmentHeadJacquetStatement
import Langlands.Representation.Aubert.GeneralLinearSpecialization
import Langlands.Representation.Mirabolic.MixedProducts

/-! # A segment head in the coordinates of an embedded Levi -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Aubert.General GeneralLinear MixedProductTensor PadicField.TopologicalData
universe u r

/-- Read the two matrices from the embedded Levi in terminal, initial order. -/
def StarLinearSegment.coordinates {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {T : F.TopologicalData} (Δ : Segment.{r,u} T) (q : ℕ) (hq : 0 < q) (hl : q < Δ.length) :
    (Δ.splitShape q hq hl).leviSubgroup F.Carrier →*
      GeneralLinear (Δ.terminal q hl).degree F.Carrier × GeneralLinear (Δ.initial q hq).degree F.Carrier where
  toFun x := (((Δ.splitShape q hq hl).leviEquiv F.Carrier).symm x (0 : Fin 2),
    ((Δ.splitShape q hq hl).leviEquiv F.Carrier).symm x (1 : Fin 2))
  map_one' := by simp; rfl
  map_mul' x y := by simp; rfl

/-- The two-block formula for a segment head, using ordinary coinvariants for
vanishing and the Haar normalization on the embedded Levi for a surviving cut. -/
def StarLinearSegmentStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (Δ : Segment.{r,u} T) (S : SmoothRep.{0,u,max u r} ℂ (GeneralLinear Δ.degree F.Carrier)),
    T.IsSegmentHead Δ S →
    (∀ (k : ℕ) (hk : 0 < k) (hn : k < Δ.degree), ¬ Δ.rank ∣ k →
      Subsingleton (Jacquet.Coinvariants S.representation
        ((BlockShape.ofPair (Δ.degree-k) k (Nat.sub_pos_of_lt hn) hk
          (Nat.sub_add_cancel hn.le)).unipotentSubgroup F.Carrier))) ∧
    ∀ (q : ℕ) (hq : 0 < q) (hl : q < Δ.length),
      letI := T.generalLinearLocallyCompactSpace Δ.degree
      letI := T.generalLinearNonarchimedean Δ.degree
      let B := Δ.splitShape q hq hl
      ∃ (X : SmoothRep.{0,u,max u r} ℂ (GeneralLinear (Δ.terminal q hl).degree F.Carrier))
        (Y : SmoothRep.{0,u,max u r} ℂ (GeneralLinear (Δ.initial q hq).degree F.Carrier)),
      T.IsSegmentHead (Δ.terminal q hl) X ∧ T.IsSegmentHead (Δ.initial q hq) Y ∧
      Nonempty (((normalizedJacquetFunctor (B.unipotentSubgroup F.Carrier) (B.leviSubgroup F.Carrier)
        (B.isClosed_unipotentSubgroup F.Carrier) B.generalSemidirectDecomposition.levi_le_normalizer).obj S).representation.Equiv
          ((external X.representation Y.representation).comp (StarLinearSegment.coordinates Δ q hq hl)))

end Langlands.Endoscopy.CoTempered
