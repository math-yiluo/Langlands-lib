import Langlands.Endoscopy.CoTempered.BadParameter

/-! # Segment parameter identities from the Weil and Deligne matrices -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure

universe u g r l

/-- The tensor formula on every segment and contragredience on the Weil
labels, with the field involution included in the unitary case. -/
structure SegmentCoordinates {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {Λ : Type l} (S : StandardModules.{g,r,l} Λ)
    (c : Option (QuadraticWeilLift F E))
    (weil : ∀ b : Λ, weilSubgroup F E →* ComplexGL (S.deg b))
    (rep : ∀ s : HalfSegment Λ, LRep nonarchimedean (weilSubgroup F E) (S.size s)) : Prop where
  formula : ∀ s w z j k r t,
      ((rep s).val (w,z)).val (finProdFinEquiv (j,r)) (finProdFinEquiv (k,t)) =
        ((artinNorm F E).half w : ℂ) ^ s.mid * (weil s.ρ w).val j k *
          GlobalGL.arthurEntry s.len z r t
  dual : ∀ b w, Matrix.trace (weil (S.dual b) w).val =
      Matrix.trace (weil b (blockAction c w)⁻¹).val

/-- Tensor coordinates for the ordinary segment parameters imply both the
twist rule and compatibility with the opposite segment. -/
def SegmentFormulaStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {Λ : Type l} (S : StandardModules.{g,r,l} Λ)
    (c : Option (QuadraticWeilLift F E))
    (weil : ∀ b : Λ, weilSubgroup F E →* ComplexGL (S.deg b))
    (rep : ∀ s : HalfSegment Λ, LRep nonarchimedean (weilSubgroup F E) (S.size s)),
    SegmentCoordinates S c weil rep →
    ∃ A : SegmentParameters S c, A.rep = rep ∧ A.Twists

end Langlands.Endoscopy.CoTempered
