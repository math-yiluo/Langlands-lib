import Langlands.Endoscopy.CoTempered.PacketDiagram
import Langlands.Endoscopy.CoTempered.PacketConclusion

/-! # Transport of the packet normalization to the maximal column -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PairedExtension MainDiagram

universe u g r i o t v k a l z j w m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

/-- The whole paired self-map on a binary Levi model is conjugate to
the normalized packet action of the sign change. -/
theorem IsBlockModel.paired_bijective {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} {R : D.Operators}
    {x : Key K} {p : B.Presentation x} {one : p.t = 1} {j : Fin p.t}
    {G Y : LocalGroup.{g}} {τ : LocalGroup.Irr.{g,r} Y}
    {A : Model B p.residual G Y τ} (h : IsBlockModel R p one j A)
    (norm : PacketCoordinates.Normalized R p) (c : p.Class) :
    Function.Bijective (A.paired c) := by
  obtain ⟨hg, hy, ht, hp, hw, ho⟩ := h
  subst G Y
  cases eq_of_heq ht
  obtain ⟨P, w, ha, hi, op⟩ := A
  dsimp only at hp hw ho
  have ep := eq_of_heq hp
  subst P
  have ew := eq_of_heq hw
  subst w
  change Function.Bijective (op c).selfMap
  rw [eq_of_heq (ho c)]
  obtain ⟨unit, ⟨_, mul, comp⟩, ext⟩ := norm c
  have bij := PacketTable.Transfers.Operators.selfMap_bijective unit mul comp ext p.flipAll
  let F := R.blockInd p one j c
  have eq := (oneBlock R p one j p.flipAll c).2.2
  constructor
  · intro x y he
    obtain ⟨a,rfl⟩ := F.surjective x
    obtain ⟨b,rfl⟩ := F.surjective y
    exact congrArg F (bij.1 (F.injective ((eq a).symm.trans (he.trans (eq b)))))
  · intro y
    obtain ⟨b,rfl⟩ := F.surjective y
    obtain ⟨a,rfl⟩ := bij.2 b
    exact ⟨F a, eq a⟩

namespace MainDiagram
open PacketSeries GenericIntertwining

/-- Transfer bijectivity through the source and translated charts at zero. -/
theorem PacketSeries.PacketCompact.bijective {V : Type t} [Group V] [TopologicalSpace V]
    {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V}
    {G : Index (Quadratic V)} {ψ : G.Param} {p : (L.table G.extension).Presentation (G.key ψ)}
    {X : StarData.{u,g,max g r,i,o}} [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {T : StarKeyData X (L.table G.extension) p}
    {Y : Index (Quadratic V)} {ψ₁ : Y.Param} {A : SortedModel X} {Q : Parabolic X.G}
    {C : A.Refined Q} (Z : PacketCompact.{u,g,r,i,o,t,v,k,a,j} L T Y ψ₁ C)
    (norm : PacketCoordinates.Normalized (L.ops G.extension) p) :
    Function.Bijective (Z.F 0) := by
  let c := selected T
  let I := maximal Z.M Z.D c
  let L₀ := maximalCoordinates Z.M Z.D c
  let w := maximalLift Z.M Z.D c
  let e := (I.extension w L₀ (Z.M.op c)).trans L₀.source
  have h : ∀ f, e (Z.F 0 f) = Z.M.paired c (L₀.source f) := by
    intro f
    rw [Series.normalized_of_compact _ _ L₀ (Z.M.op c) (Z.F 0) Z.value]
    exact maximal_selfMap Z.M Z.D c f
  have bij := Z.model.paired_bijective norm c
  constructor
  · intro f g he
    exact L₀.source.injective (bij.1 ((h f).symm.trans ((congrArg e he).trans (h g))))
  · intro g
    obtain ⟨v,hv⟩ := bij.2 (e g)
    obtain ⟨f,rfl⟩ := L₀.source.surjective v
    exact ⟨f, e.injective ((h f).trans hv)⟩

theorem packetDiagram : PacketDiagramStatement.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} := by
  intro V _ _ L G ψ p X _ _ T Λ S N y M paired A packet op norm free
  have bij := A.Z.bijective norm
  obtain ⟨D⟩ := A.diagramOfInjective packet op free bij.1
  exact ⟨bij, D.binary, D.selected, D.criterion, D.test, D.conclusion⟩

/-- Apply the diagram at the very marks carrying the scalar equations in
the reduction of Corollary 6.5.2, for each residual occurrence. -/
theorem packetTests {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V) {K : Option (Quadratic V)}
    {x : Key K} {p : (L.table K).Presentation x}
    {Λ : Type l} (S : StandardModules.{g,max g r,l} Λ) (N : p.Counts)
    (packet : L.PacketInput x.G) (norm : PacketCoordinates.Normalized (L.ops K) p)
    (free : ((L.table K).packet p.residual).MultiplicityFree)
    (marks : ∀ d : ((L.table K).packet p.residual).Occ,
      ∃ (I : StarInducing.{u,g,max g r,i,o,t,v,k} p) (Q : StarSource I S d)
        (Y : StarSelection (L.ops K) N Q),
        AtKey.{u,g,r,i,o,t,v,k,a,l,z,j,w,m,n} Y.mark Y.paired ∧ Y.X.Equation) :
    HasStarTests.{u,g,max g r,i,o,t,v,k,a} (L.ops K) p N := by
  cases x with
  | mk G eq ψ =>
    subst K
    intro d
    obtain ⟨I,Q,Y,H,eqn⟩ := marks d
    let := Y.X.nonarchimedean
    obtain ⟨_, ⟨A⟩⟩ := H
    obtain ⟨_,b,_,_,test,_⟩ := packetDiagram L Y.mark Y.paired A packet
      (by rw [Y.index]; exact Y.operator) norm free
    let M := (A.Z.refined b).maps
    exact ⟨Y.s,Y.X,Y.key,M,Y.diagram M rfl,test eqn⟩

end MainDiagram
end Langlands.Endoscopy.CoTempered
