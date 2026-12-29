import Langlands.Endoscopy.CoTempered.MixedTwoStages
import Langlands.AllFieldBZ.Representation.Classification.SegmentBinarySplit
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductPermutation

/-! # Interchange for two nested segment heads -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open AllFieldBZ AllFieldBZ.LocalFieldPackage.TopologicalData GeneralLinear MixedTwoStages
namespace MixedNestedExchange
variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData)

/-- The binary block projection with the half modulus of the upper parabolic. -/
def block (Δ : Fin 2 → Segment.{0,0} T) {l : ℕ} (h : ∑ i, (Δ i).degree = l) :
    letI := T.topology
    Block F.Carrier (Δ 0).degree (Δ 1).degree l :=
  letI := T.topology
  let B := segmentShape Δ h
  { J := B.parabolic F.Carrier
    coord := {
      toFun := fun z => (B.leviProjection F.Carrier z (0 : Fin 2),
        B.leviProjection F.Carrier z (1 : Fin 2))
      map_one' := by simp; rfl
      map_mul' := by intro x y; simp; rfl }
    half := T.parabolicHalfModulus B }

/-- First the interior, then the segment obtained by deleting only the high endpoint. -/
def pair (Γ : Segment.{0,0} T) (h : 1 < Γ.length) : Fin 2 → Segment.{0,0} T :=
  ![Γ.terminal 1 h, Γ]

theorem total (Γ : Segment.{0,0} T) (h : 1 < Γ.length) :
    ∑ i, (pair T Γ h i).degree = (Γ.terminal 1 h).degree + Γ.degree := by
  rw [Fin.sum_univ_two]; rfl

theorem revTotal (Γ : Segment.{0,0} T) (h : 1 < Γ.length) :
    ∑ i : Fin 2, (pair T Γ h i.rev).degree = (Γ.terminal 1 h).degree + Γ.degree := by
  rw [Fin.sum_univ_two, Nat.add_comm]; rfl
end MixedNestedExchange
open MixedNestedExchange

/-- For a negative segment and the interior obtained by deleting its low
endpoint, interchange the actual binary products with the same total rank. -/
def MixedNestedExchangeStatement : Prop :=
  ∀ (F : LocalFieldPackage.{0}) (T : F.TopologicalData),
    letI := T.topology
    ∀ (Γ : Segment.{0,0} T) (h : 1 < Γ.length)
      (S : SmoothRep.{0,0,0} ℂ (GeneralLinear (Γ.terminal 1 h).degree F.Carrier))
      (Y : SmoothRep.{0,0,0} ℂ (GeneralLinear Γ.degree F.Carrier)),
      T.IsSegmentHead (Γ.terminal 1 h) S → T.IsSegmentHead Γ Y →
      letI := T.generalLinearTopologicalGroup ((Γ.terminal 1 h).degree + Γ.degree)
      Nonempty (((block T (pair T Γ h) (total T Γ h)).product S Y).representation.Equiv
        ((block T (fun i => pair T Γ h i.rev) (revTotal T Γ h)).product Y S).representation)

#check MixedNestedExchangeStatement
end Langlands.Endoscopy.CoTempered
