import Langlands.Endoscopy.CoTempered.MixedEndpointStages
import Langlands.Group.GL.LocalFieldTopology

/-! # Two successive linear factors in a classical induction -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear
open Induction Induction.BinaryTensor
universe t v k i g r o u
set_option maxHeartbeats 1400000
namespace MixedTwoStages
variable {E : Type u} [Field E] [TopologicalSpace E] {n m l : ℕ}

/-- The linear subgroup, its ordered block projection and its character. -/
structure Block (E : Type u) [Field E] [TopologicalSpace E] (n m l : ℕ) where
  J : Subgroup (GeneralLinear l E)
  coord : J →* GeneralLinear n E × GeneralLinear m E
  half : J →* ℂˣ

/-- Induce the tensor with the specified linear character. -/
def Block.product [IsTopologicalGroup (GeneralLinear l E)] (D : Block E n m l)
    (X : SmoothRep.{0,u,max u r} ℂ (GeneralLinear n E))
    (Y : SmoothRep.{0,u,max u r} ℂ (GeneralLinear m E)) :
    SmoothRep.{0,u,max u r} ℂ (GeneralLinear l E) :=
  SmoothRep.of (smoothInduced D.J (Langlands.twist D.half
    ((external X.representation Y.representation).comp D.coord))) (smoothInduced_smooth _ _)

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {H M G : B.C.G}

/-- The two inverse images are the same subgroup. Both the ordered
coordinates and the products of the half characters agree there. -/
def Chart (P : TableLevi B E H M n) (Q : TableLevi B E M G m)
    (L : TableLevi B E H G l) (D : Block E n m l) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  letI := LocalGroup.isNonarchimedean (B.Y.group M)
  let p := P.equiv.toMonoidHom.comp P.decomp.projection
  let a := L.equiv.toMonoidHom.comp L.decomp.projection
  let U := (⊤ : Subgroup (GeneralLinear n E)).prod Q.P
  let W := D.J.prod (⊤ : Subgroup (B.Y.group G).X)
  let δ := inductionCharacter P.U P.P P.closed P.decomp.le_normalizer
  let ε := inductionCharacter Q.U Q.P Q.closed Q.decomp.le_normalizer
  let μ := inductionCharacter L.U L.P L.closed L.decomp.le_normalizer
  Continuous P.decomp.projection ∧ Continuous L.decomp.projection ∧
  CompactSpace (LeftQuotient Q.P) ∧ CompactSpace (LeftQuotient D.J) ∧
  ∃ (R : Subgroup (B.Y.group H).X) (hp : R ≤ P.P) (ha : R ≤ L.P)
    (hr : ∀ z : P.P, (z : (B.Y.group H).X) ∈ R ↔ p z ∈ U)
    (hs : ∀ z : L.P, (z : (B.Y.group H).X) ∈ R ↔ a z ∈ W)
    (χ : SmoothCharacter ℂ (GeneralLinear n E × (B.Y.group M).X))
    (ψ : SmoothCharacter ℂ (GeneralLinear l E × (B.Y.group G).X)),
    (∀ z, χ.toMonoidHom (p z) = δ.toMonoidHom z) ∧
    (∀ z, ψ.toMonoidHom (a z) = μ.toMonoidHom z) ∧
    ∀ z : R,
      let b := splitStagesProjection hp p hr z
      let c := ((⊤ : Subgroup (GeneralLinear n E)).prodEquiv Q.P b).2
      let q := Q.equiv (Q.decomp.projection c)
      let d := splitStagesProjection ha a hs z
      let j := (D.J.prodEquiv (⊤ : Subgroup (B.Y.group G).X) d).1
      D.coord j = (b.val.1,q.1) ∧ d.val.2 = q.2 ∧
        ψ.toMonoidHom d * D.half j = χ.toMonoidHom b * ε.toMonoidHom c
end MixedTwoStages

/-- Group the two linear factors into their single linear product. -/
def MixedTwoStagesStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ {H M G : B.C.G} {n m l : ℕ} (P : TableLevi B E H M n) (Q : TableLevi B E M G m)
      (L : TableLevi B E H G l) (D : MixedTwoStages.Block E n m l),
      letI := LocalFieldTopology.generalLinear_nonarchimedean E l
      MixedTwoStages.Chart P Q L D →
      ∀ (X : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E))
        (Y : SmoothRep.{0,u,max g u r} ℂ (GeneralLinear m E))
        (τ : SmoothRep.{0,g,max g u r} ℂ (B.Y.group G).X),
        Nonempty ((TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} P X
          (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} Q Y τ)).representation.Equiv
          (TableLevi.induceTensor.{t,v,k,i,g,max u r,o,u} L
            (MixedTwoStages.Block.product.{max g r,u} D X Y) τ).representation)

#check MixedTwoStagesStatement
end Langlands.Endoscopy.CoTempered
