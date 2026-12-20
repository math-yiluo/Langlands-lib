import Langlands.Endoscopy.CoTempered.GoodPartEndpoint
import Langlands.Endoscopy.CoTempered.GoodPartParameter
import Langlands.Endoscopy.CoTempered.GoodPartKeys

/-! # Transfer of the co-tempered scalar equation to good parity -/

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

/-- Packet, standard module and induction data at the two ranks. The assertion
about the ordinary tempered parameter is the packet support condition for
constituents of the central induction. -/
structure GoodPartInductions (Q : StarMarked R S T N j) (P : RemovedParameters Q)
    {y : Key K} (q : B.Presentation y) where
  presents : B.Presents q.residual
  M : q.Counts
  realizes : R.Realizes q M
  large : ExistenceInputs N S Q.ρ D.factors.a D.factors.b
  small : ExistenceInputs M S Q.ρ D.factors.a D.factors.b
  F : InfinitesimalData.{t,v,k,e} B.C
  dual : B.Duality
  γ : (S.linear P.b).Irr.{g,r}
  K₁ : LocalGroup.{g}
  z : Key K
  same : y.G.SameFamily z.G
  temp : z.G.Tempered z.ψ
  odd : Odd D.b → DeletesBad B T.τ z
  vertical : BadInductions N M F dual P.G γ Q.hnt.K₀ K₁ T.τ z
  unique : StandardUnique S (B.group p.residual) Q.hnt.K₀
  standard : ∀ k : (B.packet q.residual).Occ,
    InducesClass B p.residual q.residual vertical.left.full γ k ((B.packet p.residual).label j.1) →
    ∃ (m : HalfMultisegment Λ) (τ₁ : K₁.Irr.{g,r}) (L : TemperedLabel B q.residual D.factors T.base τ₁)
      (C : CentralInductions.{t,v,_,i,g,r,o,l,w,e} vertical Q.ρ D.factors.a D.factors.b τ₁),
      S.IsStandardModule ((B.packet q.residual).label k) m τ₁ ∧ B.Presents L.key ∧
      (C.T Q.hnt.τ₀ ≠ 0 → (B.P Q.ordinary.key).blocks = (B.P L.key).blocks +
        (centralPart P.d).map P.idx + (centralPart P.d).map (B.C.dualConj ∘ P.idx))

/-- The smaller marked summand, its two vertical inductions, and the common
virtual difference in the numerator and denominator. -/
structure GoodPartImage (Q : StarMarked R S T N j) (P : RemovedParameters Q) where
  y : Key K
  q : B.Presentation y
  part : GoodPart p q
  pure : (B.P q.residual).bad = 0
  cotempered : q.residual.G.CoTempered q.residual.ψ
  ambientCo : y.G.CoTempered y.ψ
  I : GoodPartInductions.{u,g,r,i,o,t,v,k,a,l,e,w} Q P q
  s : I.M.Occ
  c : (B.packet I.z).Occ
  m : HalfMultisegment Λ
  τ₁ : I.K₁.Irr.{g,r}
  L : TemperedLabel B q.residual D.factors T.base τ₁
  C : CentralInductions.{t,v,k,i,g,r,o,l,w,e} I.vertical Q.ρ D.factors.a D.factors.b τ₁
  inducing : InducesClass B p.residual q.residual I.vertical.left.full I.γ s.1
    ((B.packet p.residual).label T.inducingOcc)
  ambient : InducesClass B x y I.vertical.right.full I.γ (I.M.matchOcc s)
    ((B.packet x).label T.ambientOcc)
  shift : Q.hnt.m₀ = m + S.positive P.d
  central : C.T Q.hnt.τ₀ ≠ 0
  residual : C.V ((B.packet I.z).label c) ((B.packet T.τ).label T.residualOcc) = 1
  pair₀ : SamePairing B p.residual q.residual T.inducingOcc s.1
  pair : SamePairing B x y T.ambientOcc (I.M.matchOcc s)
  pairτ : SamePairing B T.τ I.z T.residualOcc c
  coord : GoodPartCoordinates D.factors T.base q I.z
  φ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) q.residual.G.degree
  β : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) P.b
  blocks : Realizes β ((B.P p.residual).bad.map P.blocks.piece)
  segments : Realizes β (P.d.map fun t => ⟨_, Q.ordinary.segment t⟩)
  numerator : ∀ w, character (associatedArtinRep D.factors.ψ₀) w -
    character (associatedArtinRep coord.ψ₀) w = character β w + character (reflect D.factors.lift β) w
  denominator : ∀ w, character D.factors.φπ₀ w - character φ w =
    character β w + character (reflect D.factors.lift β) w
  X : StarData.{u,g,r,i,o}
  U : StarKeyData X B q
  Y : StarMarked R S U I.M s
  factors : X.factors = coord.factors φ
  base : HEq U.base T.base
  key : U.τ = I.z
  occ : HEq U.residualOcc c
  marked : Y.ρ = Q.ρ
  multi : Y.hnt.m₀ = m
  group : Y.hnt.K₀ = I.K₁
  tempered : HEq Y.hnt.τ₀ τ₁
  ordinary : Y.ordinary.key = L.key
  parameter : HEq Y.ordinary.φ L.φ
  weil : HEq Y.ordinary.weil Q.ordinary.weil
  segment : HEq Y.ordinary.segment Q.ordinary.segment
  degree : D.factors.n = P.b + P.b + X.factors.n
  le : X.factors.n ≤ D.factors.n
  value : D.ambientValue = X.ambientValue
  odd : Odd D.b → D.residualValue = X.residualValue
  ratio : D.factors.ratio =ᶠ[𝓝[≠] 0] X.factors.ratio
  empty : X.factors.n = 0 → ∀ᶠ w in 𝓝[≠] 0, D.factors.ratio w = 1
  equation : D.Equation ↔ X.Equation

/-- The two possible outputs when the discarded GL parameter is removed.
At the split plane the smaller presentation is excluded by the Levi convention. -/
def GoodPartReductionStatement : Prop :=
  SumGammaStatement.{u,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {D : StarData.{u,g,r,i,o}} {T : StarKeyData D B p}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : J.Operators}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {N : p.Counts} {j : N.Occ}
    (Q : StarMarked R S T N j) (P : RemovedParameters Q),
    StandardRange B → BlockTraceCatalog B →
    (∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation) →
    (∀ {y : Key K} (q : B.Presentation y), GoodPart p q →
      Nonempty (GoodPartInductions.{u,g,r,i,o,t,v,k,a,l,e,w} Q P q)) →
    (∀ y : Key K, DeletesBad B x y → y.G = Index.splitEven 1 →
      (B.P y).blocks = {p.gl T.j} + {B.C.dualConj (p.gl T.j)} →
      D.b = 1 → B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 →
      Nonempty (EndpointInduction.{u,g,r,i,o,t,v,k,a,l,e} Q P y)) →
    Nonempty (GoodPartImage.{u,g,r,i,o,t,v,k,a,l,e,w} Q P) ∨
      (D.b = 1 ∧ B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 ∧
       Q.hnt.m₀ = S.positive P.d ∧ SamePairing B x T.τ T.ambientOcc T.residualOcc ∧
       lClassOf (associatedArtinRep D.factors.ψ₀) = lClassOf D.factors.φπ₀ ∧
       (∀ᶠ w in 𝓝[≠] 0, D.factors.ratio w = 1) ∧ D.Equation)

end Langlands.Endoscopy.CoTempered
