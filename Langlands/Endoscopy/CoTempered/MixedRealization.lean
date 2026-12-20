import Langlands.Endoscopy.CoTempered.MixedAubert
import Langlands.Endoscopy.CoTempered.MixedHead

/-! # The two inductions in the proof of AGIKMS Lemma 7.6.1 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet SmoothRep HarmonicAnalysis
open scoped Classical

universe u v w i g r o a z
namespace MixedRealization
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
  (R : D.Operators) {y t : Key K} (q : B.Presentation y) (p : B.Presentation t)
  (L : p.Counts) (d : Key K) {Z : Type z} (M : MixedBlocks Z)
  (F : MixedHead.Family B p.residual q.residual)
  (T : MixedHead.Comparison p.residual q.residual d D M F) (V : MixedHead.Family B t y)

/-- Agreement of tempered induction on the mixed row with the induction on
one tempered row for each residual parameter. The character is tested on the
whole ambient group, using the same Haar measure on both sides. -/
def TemperedInduction
    (param₀ : IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X →
      Option (TemperedBlockMultiset Z))
    (param : IrreducibleIsoClass.{0,g,r} ℂ (B.group y).X →
      Option (TemperedBlockMultiset Z)) : Prop :=
  ∀ φ, (∃ c : q.Class, param₀ c.val.val = some φ) →
    ∃ (u : Key K) (h : B.Presentation u) (N : h.Counts)
      (hr : (B.P h.residual).group = (B.P q.residual).group)
      (ha : (B.P u).group = (B.P y).group),
      R.Realizes h N ∧ (B.packet u).MultiplicityFree ∧
      (∀ j, param (MixedHead.identify y u ha ((B.packet u).label j)).val = some (M.extend φ)) ∧
      ∀ c : q.Class, param₀ c.val.val = some φ →
        ∃ j, MixedHead.identify q.residual h.residual hr ((B.packet h.residual).label j) = c.val ∧
          ∀ f, Character.distribution (B.group y).haar (R.ind q c) (R.adm q c) f =
            ∑ b, (B.group y).theta
              (MixedHead.identify y u ha (N.label ((B.packet h.residual).label j) b)) f

/-- The map obtained by quotienting the residual standard module after
commuting the two GL factors and splitting the tempered induction. -/
def Surjection : Prop :=
  ∀ (j : (B.packet p.residual).Occ) (c : q.Class), c.val = F.quotient j →
    ∃ f : ∀ b : L.Summand ((B.packet p.residual).label j),
      (V.standard (L.matchOcc ⟨j,b⟩)).rep.representation.IntertwiningMap (R.ind q c),
      ∀ y, ∃ x : ∀ b, (V.standard (L.matchOcc ⟨j,b⟩)).rep, ∑ b, f b (x b) = y

/-- Partial tempered parameters on irreducible classes and the two
comparisons of induced representations. -/
structure Data where
  param₀ : IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X → Option (TemperedBlockMultiset Z)
  param : IrreducibleIsoClass.{0,g,r} ℂ (B.group y).X → Option (TemperedBlockMultiset Z)
  detects₀ : ∀ π : LocalGroup.Irr.{g,r} (B.group q.residual),
    param₀ π.val ≠ none ↔ (B.group q.residual).Tempered π
  detects : ∀ π : LocalGroup.Irr.{g,r} (B.group y), param π.val ≠ none ↔ (B.group y).Tempered π
  diagonal : ∀ j, param₀ (MixedHead.identify q.residual d T.same ((B.packet d).label j)).val =
    some M.diagonal
  tempered : TemperedInduction R q M param₀ param
  surjection : Surjection R q p L F V
end MixedRealization

/-- Construct the inputs of the mixed induction argument. Every induced
summand from a residual head occurs once in the ambient packet and is itself
the head attached to a constituent of the corresponding tempered induction. -/
def MixedRealizationStatement : Prop :=
  MixedHeadStatement.{u,v,w,i,g,r,o,a,z} →
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {y t : Key K} (q : B.Presentation y) (N : q.Counts)
    (p : B.Presentation t) (L : p.Counts) (d : Key K) {Z : Type z} (M : MixedBlocks Z)
    (F : MixedHead.Family B p.residual q.residual)
    (T : MixedHead.Comparison p.residual q.residual d D M F) (V : MixedHead.Family B t y)
    (_data : MixedRealization.Data R q p L d M F T V),
    B.TemperedMembers d → B.Paired d → B.Independent q.residual → D.ECR2 q.residual →
    R.Realizes p L → R.Realizes q N → B.Independent y →
    Nonempty (MixedInputs.{z,g,r,g,r,i,i,i,o,o,o,o,o,o,o} M (MixedAubert.counts q N)) ∧
      ∀ j, (B.packet q.residual).multiplicity (F.quotient j) = 1 ∧
        (∃ k, (B.packet q.residual).label k = F.quotient j ∧
          ∀ s, B.sign q.residual k s = B.sign p.residual j (T.erase s)) ∧
        ∀ b : N.Summand (F.quotient j), (B.packet y).multiplicity (N.label (F.quotient j) b) = 1 ∧
          ∃ l : L.Summand ((B.packet p.residual).label j),
            N.label (F.quotient j) b = V.quotient (L.matchOcc ⟨j,l⟩)

end Langlands.Endoscopy.CoTempered
