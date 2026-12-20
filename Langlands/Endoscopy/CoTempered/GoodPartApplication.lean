import Langlands.Endoscopy.CoTempered.GoodPartReduction

/-! # Applying the reduction at arbitrary inducing parity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne StandardParameter StandardModules
open Langlands.VirtualRepresentation.Weil Filter _root_.Topology
open scoped Classical

universe u g r i o t v k a l e w

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}

/-- Input for a nontrivial removal. Neither of the two comparison results for
L-representations and gamma factors is part of these data. -/
structure GoodPartModels (Q : StarMarked R S T N j) where
  P : RemovedParameters Q
  range : StandardRange B
  catalog : BlockTraceCatalog B
  induced : ∀ {y : Key K} (q : B.Presentation y), GoodPart p q →
    Nonempty (GoodPartInductions.{u,g,r,i,o,t,v,k,a,l,e,w} Q P q)
  endpoint : ∀ y : Key K, DeletesBad B x y → y.G = Index.splitEven 1 →
    (B.P y).blocks = {p.gl T.j} + {B.C.dualConj (p.gl T.j)} →
    D.b = 1 → B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 →
    Nonempty (EndpointInduction.{u,g,r,i,o,t,v,k,a,l,e} Q P y)

/-- A marked scalar problem is already of good inducing parity, admits a
strictly smaller good-parity problem with equivalent equation, or is solved
by the calculation at the exceptional split plane. -/
def GoodPartApplicationStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}
    (Q : StarMarked R S T N j),
    ((B.P p.residual).bad ≠ 0 → Nonempty (GoodPartModels.{u,g,r,i,o,t,v,k,a,l,e,w} Q)) →
    (B.P p.residual).bad = 0 ∨
    ∃ Z : GoodPartModels.{u,g,r,i,o,t,v,k,a,l,e,w} Q,
      (∃ A : GoodPartImage.{u,g,r,i,o,t,v,k,a,l,e,w} Q Z.P,
        A.X.factors.n < D.factors.n ∧ (D.Equation ↔ A.X.Equation)) ∨
      (D.b = 1 ∧ B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 ∧
       Q.hnt.m₀ = S.positive Z.P.d ∧ SamePairing B x T.τ T.ambientOcc T.residualOcc ∧
       lClassOf (associatedArtinRep D.factors.ψ₀) = lClassOf D.factors.φπ₀ ∧
       (∀ᶠ w in 𝓝[≠] 0, D.factors.ratio w = 1) ∧ D.Equation)

end Langlands.Endoscopy.CoTempered
