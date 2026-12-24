import Langlands.Endoscopy.CoTempered.StarDerivativeBound
import Langlands.Endoscopy.CoTempered.StarSplitDerivative
import Langlands.Endoscopy.ECR.SmallComparison

/-! # Jacquet diagrams from stable transfer and splits with one negative copy -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR ECR.DerivativeRank ECR.Spectrum
open scoped Classical
universe u v w i g r o t z
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}

/-- A twisted calculation on the stable subspace for one factor. Only
orders zero and one require a sign in the input. -/
structure StarJacquetFactor (S : Spectrum.{u,v,w,g,r} C) where
  P : ECR.Parameter.{u,v,w,i} C
  Q : ECR.Parameter.{u,v,w,i} C
  L : PacketAt.{u,v,w,i,g,r,o} S P
  M : PacketAt.{u,v,w,i,g,r,o} S Q
  copies : Finset P.I
  simple : M.MultiplicityFree
  index : M.Occ
  U : Type t
  F : Module.End ℕ (U →₀ ℕ)
  src : S.Irr P.group ↪ U
  tgt : S.Irr Q.group ↪ U
  A : StableSubspace.{z,t} F
  start : packet src L ∈ A.stable
  finish : packet tgt M ∈ A.stable
  ε : ℂ
  sign : copies.card ≤ 1 → ε = 1 ∨ ε = -1
  top : divided A.K copies.card (A.T ⟨packet src L, start⟩) = ε • A.T ⟨packet tgt M, finish⟩
  above : divided A.K (copies.card+1) (A.T ⟨packet src L, start⟩) = 0

/-- The ordinary transfer at one pair of occurrence vectors. The source is
specified by tests on its rank and the target by the supported tests. -/
structure StarJacquetTransfer {P Q : ECR.Parameter.{u,v,w,i} C}
    (L : PacketAt.{u,v,w,i,g,r,o} S P) (M : PacketAt.{u,v,w,i,g,r,o} S Q) {U : Type t}
    (F : Module.End ℕ (U →₀ ℕ)) (s : S.Irr P.group ↪ U) (a : S.Irr Q.group ↪ U)
    (copies : Finset P.I) (x : A P.I) (y : A Q.I)
    (left right : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S) where
  negative : left.copies.card = (copies.filter fun j => x j ≠ 0).card
  positive : right.copies.card = (copies.filter fun j => x j = 0).card
  transfer : left.A.stable →ₗ[ℂ] right.A.stable →ₗ[ℂ] (U →₀ ℂ)
  compatible : DividedTransfer.Compatible (X := ↥left.A.stable) (Y := ↥right.A.stable)
    ((complexEnd left.F).restrict left.A.invariant)
    ((complexEnd right.F).restrict right.A.invariant) (complexEnd F) transfer
  value : S.Irr P.group →₀ ℂ
  source : transfer ⟨packet left.src left.L, left.start⟩ ⟨packet right.src right.L, right.start⟩ =
    Finsupp.linearCombination ℂ (fun p => Finsupp.single (s p) 1) value
  tests : S.SourceTests L x value
  target : ∀ f, S.Support Q (y + Q.sArthur) f →
    S.realize Q.group (Finsupp.lcomapDomain (R := ℂ) a a.injective
      (transfer ⟨packet left.tgt left.M, left.finish⟩ ⟨packet right.tgt right.M, right.finish⟩)) f =
      (↑(C.kind Q.group).index : ℂ) * S.distribution Q M (y + Q.sArthur) f

namespace StarJacquetFactor
variable (B : StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)

abbrev D := coeff B.F B.copies.card B.src B.tgt

def Valid : Prop := B.ε = 1 ∧ B.L.StableDerivative B.M B.D 1

/-- These hypotheses are used only for factors of order greater than one. -/
structure Step (Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)) : Prop where
  induce : ∃ G, CuspidalDerivative B.F G
  sourceSimple : B.L.MultiplicityFree
  distinct : Function.Injective B.L.pairing
  sourceIndependent : LinearIndependent ℂ (S.theta B.P.group)
  independent : LinearIndependent ℂ (S.theta B.Q.group)
  component : C.kind B.P.group = .evenO → S.ComponentTests B.P.group ∧
    ∃ d : S.DetTwist B.P.group, Nonempty (d.PacketAction B.L)
  twist : C.kind B.Q.group = .evenO → Nonempty (S.TwistComparison B.L B.M B.D)
  split : ∀ x : Packet.A B.P.I, (B.copies.filter fun j => x j ≠ 0).card = 1 →
    ∃ y, B.Q.family.det y = B.P.family.det x ∧ ∃ n ∈ Z, ∃ m ∈ Z,
      Nonempty (StarJacquetTransfer B.L B.M B.F B.src B.tgt B.copies x y n m)

end StarJacquetFactor

/-- A family closed under splits isolating one negative copy yields normalized
stable factors and a recursive family for every outer comparison using them. -/
def StarFactorDiagramsStatement : Prop :=
  StarDerivativeBoundStatement.{t,r,i,o} → StarSplitDerivativeStatement.{t,r,r,i,i,o,o} →
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    (Z : Set (StarJacquetFactor.{u,v,w,i,g,r,o,t,z} S)),
    (∀ B ∈ Z, 1 < B.copies.card → B.Step Z) →
    (∀ B ∈ Z, B.Valid) ∧
    ∃ T : Set (ScalarDatum.{u,v,w,i,g,r,o} S), ScalarDatum.Recursion T ∧
    ∀ {P Q : ECR.Parameter.{u,v,w,i} C} (L : PacketAt.{u,v,w,i,g,r,o} S P)
      (M : PacketAt.{u,v,w,i,g,r,o} S Q) {U : Type t} (F : Module.End ℕ (U →₀ ℕ))
      (s : S.Irr P.group ↪ U) (a : S.Irr Q.group ↪ U) (copies : Finset P.I)
      (x : A P.I) (y : A Q.I), LinearIndependent ℂ (S.theta P.group) →
      (C.kind P.group = .evenO → S.ComponentTests P.group ∧
        ∃ d : S.DetTwist P.group, Nonempty (d.PacketAction L)) →
      (∃ n ∈ Z, ∃ m ∈ Z, Nonempty (StarJacquetTransfer L M F s a copies x y n m)) →
      ∃ n ∈ T, ∃ m ∈ T, Nonempty (S.JacquetDiagram.{u,v,w,i,g,r,o,t,i} L M
        (coeff F copies.card s a) copies x y n m)

end Langlands.Endoscopy.CoTempered
