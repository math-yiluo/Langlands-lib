import Langlands.Endoscopy.CoTempered.BlockParameter
import Langlands.Endoscopy.CoTempered.SegmentParameter
import Langlands.Endoscopy.CoTempered.ParameterSum
import Langlands.Endoscopy.Parameter.ArthurWeights

/-! # The GL parameter of the removed Arthur blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne

universe u g r i o t v k l
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {c : Option (QuadraticWeilLift F E)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}

/-- Shifting the midpoint of a segment twists its L-parameter by the
corresponding power of the norm. The integer `j` is twice the midpoint. -/
def SegmentParameters.Twists (A : SegmentParameters S c) : Prop :=
  ∀ (ρ : Λ) (a : ℕ+) (j : ℤ) (z : weilSubgroup F E × SL₂),
    character (A.rep ⟨ρ,j,a⟩) z =
      character (A.rep (HalfSegment.central ρ a)) z *
        (((artinNorm F E).halfCharacter ^ j) z.1 : ℂ)

/-- Match an Arthur block to its string of GL segments by giving its tensor
presentation before restriction to the norm diagonal. -/
def BlockParameters.String (R : BlockParameters B c) (A : SegmentParameters S c)
    (b : B.C.Block) (d : HalfMultisegment Λ) : Prop :=
  ∃ (ρ : Λ) (a n : ℕ+), d = HalfMultisegment.gl ρ a n ∧
    ∃ ψ : ARep nonarchimedean (weilSubgroup F E) (S.size (HalfSegment.central ρ a) * n.val),
      GlobalGL.TensorFormula (S.deg ρ * a) n (A.rep (HalfSegment.central ρ a)) ψ.val ∧
      ∀ z, Matrix.trace ((R.rep b).val z).val = Matrix.trace (ψ.val z).val

/-- A GL standard multisegment obtained from the Arthur strings realizes the
same L-parameter as their restriction to the norm diagonal. -/
def BadParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {c : Option (QuadraticWeilLift F E)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (R : BlockParameters B c) (A : SegmentParameters S c)
    (M : Multiset B.C.Block) (L : B.C.Block → HalfMultisegment Λ)
    {b : ℕ} {d : HalfMultisegment Λ} (_D : S.GLModel b d),
    d = M.bind L → A.Twists → (∀ j ∈ M, R.String A j (L j)) →
    (∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup F E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation) →
    ∃ β : LRep nonarchimedean (weilSubgroup F E) b,
      Realizes β (M.map R.piece) ∧ Realizes β (d.map A.piece)

end Langlands.Endoscopy.CoTempered
