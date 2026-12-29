import Langlands.Endoscopy.CoTempered.OrderedChartConstruction
import Langlands.Endoscopy.CoTempered.ChartChoice
import Langlands.Endoscopy.CoTempered.CompactOuter
import Langlands.Endoscopy.CoTempered.OrderedScalarApplication

/-! # Selected compact comparisons in the ordered scalar application -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

section
open GenericIntertwining
universe u v w i g r o k n m v₁ v₂

variable {E : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,m} E} {t : ℕ}
  (D : Presentation.{u,v,w,i,g,r,o,k,n,m} S T (t+1))
  (I : Presentation.{u,v,w,i,g,r,o,k,n,m} S M t)
  (O : Presentation.{u,v,w,i,g,r,o,k,n,m} M T 1)

/-- Tests of the final reflection on the compact models for one occurrence. -/
abbrev OuterStageTests [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G] [T2Space T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    (gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (E.C.dim (O.block 0)) E.E))
    (inner : ∀ c : S.Irr, StageView (D.ind c)
      (gl.representation.comp (⊤ : Subgroup (GeneralLinear (E.C.dim (O.block 0)) E.E)).subtype)
      (twist (I.ind c).half.toMonoidHom (I.ind c).levi.representation))
    [∀ c : S.Irr, CompactSpace (Induction.LeftQuotient (I.ind c).P)] (j : I.data.Occ) :=
  let c := S.packet.label j.1
  let x := M.packet.label (I.data.matchOcc j)
  MainDiagram.OuterTests.{g,r,v₁,v₂} (D.ind c) (O.ind x) gl ((inner c).firstTop gl.property)
      (I.emb c j.2).toLinearMap (D.op c (D.refl (Fin.last t))) (O.op x (O.refl 0))

set_option maxHeartbeats 1200000 in
/-- Models of the inner reflections and compact tests of the outer reflection. -/
structure CompactStage [LocallyCompactSpace T.G] [NonarchimedeanGroup T.G] [T2Space T.G]
    [SecondCountableTopology T.G] [LocallyCompactSpace M.G] [NonarchimedeanGroup M.G]
    [LocallyCompactSpace (GeneralLinear (E.C.dim (O.block 0)) E.E)]
    [NonarchimedeanGroup (GeneralLinear (E.C.dim (O.block 0)) E.E)] where
  keep : ∀ j, I.block j = D.block j.castSucc
  last : O.block 0 = D.block (Fin.last t)
  gl : SmoothRep.{0,u,r} ℂ (GeneralLinear (E.C.dim (O.block 0)) E.E)
  inner : ∀ c : S.Irr, StageView (D.ind c)
      (gl.representation.comp (⊤ : Subgroup (GeneralLinear (E.C.dim (O.block 0)) E.E)).subtype)
      (twist (I.ind c).half.toMonoidHom (I.ind c).levi.representation)
  [compact : ∀ c : S.Irr, CompactSpace (Induction.LeftQuotient (I.ind c).P)]
  reflect : ∀ (c : S.Irr) (j : Fin t), (inner c).InnerLine (D.op c (D.refl j.castSucc))
  factor : ∀ (c : S.Irr) (j : Fin t), (reflect c j).SecondFactor (I.op c (I.refl j))
  outer : ∀ j : I.data.Occ, OuterStageTests.{u,v,w,i,g,r,o,k,n,m,v₁,v₂} D I O gl inner j

end

namespace PacketCoordinates
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind UntwistedGL
universe u v w i g r o a z v₁ v₂

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {A : PacketCoordinates B} {R : D.Operators} {G : Index (Quadratic W)}
    {Y : A.Charts R G} (C : Selection Y)

set_option maxHeartbeats 1800000 in
/-- Merged models and compact comparisons for the chosen splittings. -/
structure SelectedTests : Prop where
  merge : ∀ {L M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x : Key K}
    (p : B.Presentation x) (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2)),
    Chosen C x p P →
    ∃ (J : P.Merged)
      (hc : IsClosed (J.shape.parabolic A.blocks.E : Set (GeneralLinear J.rank A.blocks.E)))
      (_ : LocallyCompactSpace M.G) (_ : NonarchimedeanGroup M.G)
      (_ : SecondCountableTopology M.G)
      (_ : LocallyCompactSpace L.G) (_ : NonarchimedeanGroup L.G)
      (_ : LocallyCompactSpace (GeneralLinear J.rank A.blocks.E))
      (_ : NonarchimedeanGroup (GeneralLinear J.rank A.blocks.E))
      (X : P.PermutationRealization J hc),
      ∀ σ, RowModel.{u,z,u,r} (X.op σ) J.shape (outsideFirst J σ.val)
  stage : ∀ {L U M : Level.{u,v,w,i,g,r,o,max g (r+1)} A.blocks} {t : ℕ} {x y : Key K}
    (p : B.Presentation x) (q : B.Presentation y) (s : B.Presentation x),
    q.residual = p.residual → s.residual = y →
    ∀ (P : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L M (t+2))
      (I : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} L U (t+1))
      (O : Presentation.{u,v,w,i,g,r,o,o,i,max g (r+1)} U M 1),
      Chosen C x p P → Chosen C y q I → Chosen C x s O →
      (∀ j, I.block j = P.block j.castSucc) → O.block 0 = P.block (Fin.last (t+1)) →
      ∃ (_ : LocallyCompactSpace M.G) (_ : NonarchimedeanGroup M.G)
        (_ : T2Space M.G) (_ : SecondCountableTopology M.G)
        (_ : LocallyCompactSpace U.G) (_ : NonarchimedeanGroup U.G)
        (_ : LocallyCompactSpace (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E))
        (_ : NonarchimedeanGroup (GeneralLinear (A.blocks.C.dim (O.block 0)) A.blocks.E)),
        Nonempty (CompactStage.{u,v,w,i,g,r,o,o,i,max g (r+1),v₁,v₂} P I O)

end PacketCoordinates

open Langlands.Endoscopy.Classification Parameter Packet PacketCoordinates Tempered
open PacketTable.Transfers LocalGroup.OrderedOrbits OrderedSwap
open scoped Classical

universe g r i o w t v k a l s e₁ h z₂ j₃ d m₁ n₁ b₁ v₁ v₂ f b d₁ f₁ q₁ j₂ z₁ s₂ s₃ z₄ z

set_option maxHeartbeats 6500000 in
/-- Use the prescribed residual reflections and compare only one splitting of each
realized parabolic. Read the tests, distinguished actions and scalar relation on
the original local system. -/
def OrderedChartApplicationStatement : Prop :=
  OrderedAubertStatement.{t,v,k,i,g,max (g+1) r,o,a,s} →
  OrderedCriteria.{t,v,k,i,g,max (g+1) r,o,a} →
  Classification.OrderedConnectedStatement.{t,v,k,i,g,r,o} →
  OrderedOrbitalStatement.{g,g} →
  PacketTable.Transfers.OrderedMatchingStatement.{t,v,k,i,g,max (g+1) r,o,a,g,z} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max (g+1) r,o,a} V) (C : Comparisons V)
    (G : Index (Quadratic V)),
    (L.componentClaims C).Below G → L.ComponentEarly C G → StarTablePairings L G →
    (L.table G.extension).TrivialEndpoint →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.Tempered x.ψ →
      (L.table G.extension).EvenAction x) →
    (L.table G.extension).OrdinaryDeterminants →
    ∀ {Λ : Type l} {S : StandardModules.{g,max (g+1) r,l} Λ}
      (A : StarCommonField.{g,g,max (g+1) r,i,o,t,v,k,l} (L.table G.extension) S)
      (U : PacketTable.AubertFamily.{t,v,k,i,g,max (g+1) r,o,s} (L.table G.extension) G.degree)
      (rows : StarRowModels.{g,g,max (g+1) r,i,o,t,v,k,a,l,s} (L := L) (G := G) U A),
    (L.table G.extension).TensorCatalog A.M.rep →
    (L.table G.extension).CommonTwist A.M.rep →
    (∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
      (L.transfer G.extension).WeilChoices A.M.rep x.G) →
    U.Star → U.Virtual → StarSpectral.InRange (L.transfer G.extension) G.degree →
    ∀ (W : Type w) [DecidableEq W], Nonempty (W ≃ A.P.Label) →
    let R := StarBounded.cut G.degree L
    let F := StarBounded.field G.degree A
    let U' := StarBounded.family U
    let B := withFamilyConjugation.{t,v,k,i,g,max (g+1) r,o}
      (StarBounded.coordinates G.degree rows.coordinates)
    let H := A.P.F.canonicalTopologicalData
    letI := H.topology
    letI := H.valuativeRel
    letI := H.localField
    ∀ (T : (R.table G.extension).Operators.{t,v,k,i,g,r,o,g} A.P.F.Carrier)
      (I : Reflections.{t,v,k,i,g,max (g+1) r,o} (R.table G.extension)),
    Nonempty (OrderedRowApplication.Data.{t,v,k,i,g,r,o,a,l,f,b,d₁,s,z}
      A.P.F.Carrier R G U' F T I) →
    PreservesReflection.{t,v,k,i,g,max (g+1) r,o,a} (R.ops G.extension) G I →
    (∀ (Y : B.Charts (R.ops G.extension) G), UsesReflections.{t,v,k,i,g,max (g+1) r,o,a} I Y →
      ∃ C : Selection Y, SelectedTests.{t,v,k,i,g,max (g+1) r,o,a,b₁,v₁,v₂} C) →
    (StarComponentInputs R G U' →
      StarDirectModels.{g,g,max (g+1) r,i,o,w,t,v,k,a,l,s,f₁,q₁,j₂,z₁,s₂,s₃,z₄} R G F U' W) →
    (StarComponentInputs R G U' → ∀ (x : Key G.extension), InRange G x →
      ∀ p : (R.table G.extension).Presentation x,
      p.t = 1 → ∀ (N : p.Counts), (R.ops G.extension).Realizes p N →
      StarOneDiagram.{g,g,max (g+1) r,i,o,t,v,k,a,l,e₁,h,z₂,j₃,d,m₁,n₁} R F N) →
    (∀ x : Key G.extension, InRange G x → StarTestsAt.{g} L x) ∧
    (∀ x : Key G.extension, InRange G x → StarDistinguishedAt L x) ∧
    ∀ ψ, G.CoTempered ψ → (L.ops G.extension).Scalar (G.key ψ)

end Langlands.Endoscopy.CoTempered
