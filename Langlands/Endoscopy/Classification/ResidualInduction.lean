import Langlands.Endoscopy.Classification.PairRemoval
import Langlands.Endoscopy.Classification.InducedUnitarity
import Langlands.Endoscopy.ECR.ParabolicDescent

/-! # Normalized induction from a smaller packet via residual tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Packet.BlockProjection ECR.Parabolic
open scoped Classical

universe u v w i g r o a l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

namespace ProperInduction
variable (p : B.ProperInduction x)

abbrev glBlocks := Finset.univ.val.map p.gl

/-- The new GL pairs lie on the positive side at a padded representative.
The identity for the Arthur element only holds in the component quotient. -/
structure Alignment : Prop where
  incl : BlockInclusion p.keep (B.P x).family (B.P p.residual).family
  det : ∀ s, (B.P x).family.det (pad p.keep s) = (B.P p.residual).family.det s
  shift : (B.P x).family.centralRelations.mkQ (pad p.keep (B.P p.residual).sArthur) =
    (B.P x).family.centralRelations.mkQ (B.P x).sArthur
  negative : ∀ s, (B.P x).minus (pad p.keep s) = (B.P p.residual).minus s
  positive : ∀ s, (B.P x).plus (pad p.keep s) =
    (B.P p.residual).plus s + p.glBlocks + p.glBlocks.map B.C.dualConj

abbrev MatrixOfClasses := B.S.Irr (B.P p.residual).group → B.S.Irr (B.P x).group →₀ ℂ

/-- Realize the matrix of induction on the residual support. No marking
or identification with the packet at the target is part of the data. -/
structure Unmarked (T : B.GeneralLinear) (P : ParabolicModel (B.group x).X (p.Levi T))
    (I : p.MatrixOfClasses) where
  summand : B.S.Irr (B.P p.residual).group → Type o
  [finite : ∀ c, Fintype (summand c)]
  label : ∀ c, summand c → B.S.Irr (B.P x).group
  splitting : ∀ c : p.Class, Summands (p.ind T P c) (fun b : summand c.val =>
    ((B.group x).model (label c.val b)).representation)
  matrix : ∀ c : p.Class, I c.val = ∑ b, Finsupp.single (label c.val b) 1

attribute [instance] Unmarked.finite

variable (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks} {I : p.MatrixOfClasses}

/-- Compare the actual embeddings of the table at `s` and its padding.
For a single tensor, the ordinary ECR2 equations suffice. -/
def TransferTests (J : Induction A B.S (B.P p.residual) (B.P x) I) : Prop :=
  ∀ s, let small := D.E p.residual s
       let large := D.E x (pad p.keep s)
       ∃ F : Factors.{u,v,w,i,g,max g (r+1),o,a,g,l} A small large,
       ∀ f, B.S.Support (B.P x) (pad p.keep s) f →
         ∃ (n : ℕ) (h : Fin n → large.Tests) (k : Fin n → small.Tests)
           (f₀ : B.S.Test (B.P p.residual).group),
           MatchesSum large f h ∧ f₀.val = J.contract f ∧ MatchesSum small f₀ k ∧
           (∀ j, F.Linked (h j) (k j)) ∧
           (n ≠ 1 → TensorRelation (B.packet x) large n ∧
             TensorRelation (B.packet p.residual) small n)

def Twists (I : p.MatrixOfClasses) : Prop :=
  B.C.kind (B.P x).group = .evenO →
    Nonempty (B.S.TwistComparison (B.packet p.residual) (B.packet x) I)

def Supported (I : p.MatrixOfClasses) : Prop :=
  B.S.SupportedIdentity (B.packet p.residual) (B.packet x) (pad p.keep) I

end ProperInduction

namespace Transfers.Operators
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} (R : D.Operators)

/-- Normalization on the self-dual rows. The other rows use transfer of
constant terms and finite splittings on the residual support. -/
structure ResidualInput (x : Key K) : Prop where
  removal : B.PairRemoval x
  normalized : ∀ (p : B.Presentation x), p.t = 1 → (R.model p).Normalized (B.group x)
  transfer : ∀ (p : B.ProperInduction x), p.t = 1 →
    ¬ (∀ j, B.C.dualConj (p.gl j) = p.gl j) →
    ∃ (P : ParabolicModel (B.group x).X (p.Levi R.linear))
      (A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks) (I : p.MatrixOfClasses)
      (J : Induction A B.S (B.P p.residual) (B.P x) I),
      P.Normalized (B.group x) ∧ Nonempty (p.Unmarked R.linear P I) ∧
        p.TransferTests D J ∧ p.Twists I

def NormalizedInduction (x : Key K) : Prop :=
  ∃ (p : B.ProperInduction x) (P : ParabolicModel (B.group x).X (p.Levi R.linear)),
    P.Normalized (B.group x) ∧ ∃ d : p.Decomposition R.linear P, d.Assigned

end Transfers.Operators
end PacketTable

/-- The distributional conclusion, the extraction of marked occurrences,
and the specialization after the all-parameter stage. -/
def ResidualInductionStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (p : B.ProperInduction x),
    p.Alignment ∧
    (∀ (D : B.Transfers.{u,v,w,i,g,r,o,a})
      {A : GeneralLinearData.{u,v,w,l} B.C p.glBlocks} {I : p.MatrixOfClasses}
      (J : Induction A B.S (B.P p.residual) (B.P x) I),
      D.ECR2 x → D.ECR2 p.residual → p.TransferTests D J → p.Supported I) ∧
    ∀ (T : B.GeneralLinear) (P : ParabolicModel (B.group x).X (p.Levi T))
      (I : p.MatrixOfClasses), Nonempty (p.Unmarked T P I) → p.Supported I → p.Twists I →
      ∃ d : p.Decomposition T P, d.Assigned) ∧
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (C : Comparisons W) (G : Index (Quadratic W)), (L.claims C).Below G →
    (L.claims C).AllParameters G → ∀ ψ, ¬ G.Tempered ψ →
      let B := L.table G.extension
      let x := G.key ψ
      let R := L.ops G.extension
      ¬ ((B.P x).bad = 0 ∧ Function.Injective (B.P x).block) →
        R.ResidualInput.{u,v,w,i,g,r,o,a,l} x → R.NormalizedInduction x

end Langlands.Endoscopy.Classification
