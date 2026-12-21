import Langlands.Endoscopy.CoTempered.StarSourceField

/-! # The common field through selection and deletion of bad blocks -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind PacketCoordinates
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
universe u g r i o t v k a l e h

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}

/-- The common choices before selecting any packet summand. -/
structure StarCommonField (B : PacketTable.{t,v,k,i,g,r,o} K) (S : StandardModules.{g,r,l} Λ) where
  P : StarPlace.{u,t} V
  M : StarFieldModels P B
  C : BlockParameters B P.lift
  rep : C.rep = M.rep
  ext : K = none ↔ P.lift = none
  base : P.lift = none → P.E = baseExtension P.F
  ψF : AdditiveCharacter P.F (baseExtension P.F)
  μ : HaarMeasure P.F P.E
  selfDual : CommonClosureSpectral.IsSelfDual P.F P.E
    (traceCharacter P.F (baseExtension P.F) P.E bot_le ψF) μ
  E : StarSegmentData P S

namespace StarCommonField
variable (A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S)

/-- Fix the place and Fourier data, allowing the residual parameter to change. -/
def Fixes (F : StarFactors.{u}) (e : V ≃ₜ* localWeilGroup F.F) : Prop :=
  F.place e = A.P ∧ F.a = 1 ∧ HEq F.ψF A.ψF ∧ HEq F.μ A.μ

/-- The marked occurrences with these choices and the same segment representatives. -/
def domain {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (R : J.Operators) :
    StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S :=
  fun {_ _ X T _ _} H => A.Fixes X.factors T.base ∧ HEq H.ordinary.weil A.E.weil ∧
    HEq H.ordinary.segment A.E.segment

/-- Standard modules of the inducing packet, with the hypotheses of Lemma 6.4.2
at the actual length of the selected catalog block. -/
def Rows {x : Key K} {p : B.Presentation x} (N : p.Counts) (j : Fin p.t) : Prop :=
  ∀ d : (B.packet p.residual).Occ, ∃ X : StarStandardRow A.M A.E p j d,
    ExistenceInputs N S X.ρ 1 ⟨_, B.C.arthurPos (p.gl j)⟩

end StarCommonField
end

variable {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table K) S)
    {x : Key K} {p : (L.table K).Presentation x}

set_option maxHeartbeats 2000000 in
/-- The induction comparisons needed when the inducing parameter has bad blocks. -/
structure StarFieldDeletions (N : p.Counts) : Prop where
  deletion : ∀ {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table K) p}
    {y : N.Occ} (H : StarMarked (L.ops K) S T N y), A.domain (L.ops K) H →
    ExistenceInputs N S H.ρ X.factors.a X.factors.b → ((L.table K).P p.residual).bad ≠ 0 →
    ∃ P : RemovedParameters H,
      (∀ {z : Key K} (q : (L.table K).Presentation z), GoodPart p q →
        Nonempty (GoodPartInductions.{u,g,max g r,i,o,t,v,k,a,l,e,h} H P q)) ∧
      (∀ z : Key K, DeletesBad (L.table K) x z → z.G = Index.splitEven 1 →
        ((L.table K).P z).blocks = {p.gl T.j} + {(L.table K).C.dualConj (p.gl T.j)} →
        X.b = 1 → (L.table K).C.dimension (Finset.univ.val.map ((L.table K).P p.residual).block) = 0 →
        Nonempty (EndpointInduction.{u,g,max g r,i,o,t,v,k,a,l,e} H P z))

set_option maxHeartbeats 2000000 in
/-- Produce both the Weil coordinates on the induction domain and the inputs
for the application at each one-factor presentation. -/
def StarPresentationFieldStatement : Prop :=
  StarFieldStatement.{u,g,max g r,i,o,t,v,k} → StarSourceFieldStatement.{u,g,max g r,i,o,t,v,k,l} →
  CompleteReducibilityStatement.{u} → StarTensorStatement.{u,g,max g r,i,o,t,v,k} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)) {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}
    (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S)
    (_ : PacketCoordinates (L.table G.extension)), StandardRange (L.table G.extension) →
    (∀ {x : Key G.extension} {p : (L.table G.extension).Presentation x}
      {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table G.extension) p}
      {N : p.Counts} {y : N.Occ} (H : StarMarked (L.ops G.extension) S T N y),
      starScope L G (A.domain (L.ops G.extension)) H →
      ((L.table G.extension).P p.residual).bad = 0 → StarWeilCoordinates T A.P.Label) ∧
    ∀ (x : Key G.extension), InRange G x → ∀ p : (L.table G.extension).Presentation x,
      p.t = 1 → ∀ (j₀ : Fin p.t) (N : p.Counts), A.Rows N j₀ →
      StarFieldDeletions.{u,g,r,i,o,t,v,k,a,l,e,h} L A N →
      ∀ d : ((L.table G.extension).packet p.residual).Occ,
      ∃ (I : StarInducing.{u,g,max g r,i,o,t,v,k} p) (Q : StarSource I S d),
        ExistenceInputs N S Q.ρ I.F.a I.F.b ∧
        ∀ U : StarSelection (L.ops G.extension) N Q,
          A.domain (L.ops G.extension) U.mark ∧
          ExistenceInputs N S U.mark.ρ U.X.factors.a U.X.factors.b ∧
          (((L.table G.extension).P p.residual).bad ≠ 0 →
            Nonempty (StarDeletion.{u,g,max g r,i,o,t,v,k,a,l,e,h} U.mark
              (A.domain (L.ops G.extension))))

end Langlands.Endoscopy.CoTempered
