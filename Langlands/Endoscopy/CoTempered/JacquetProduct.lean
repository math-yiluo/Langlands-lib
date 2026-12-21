import Langlands.Endoscopy.CoTempered.JacquetMarks
import Langlands.Endoscopy.CoTempered.JacquetInsertion
import Langlands.Endoscopy.CoTempered.JacquetRank

/-! # The ordered negative product on two selected packet cases -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR.NegativeExtraction JacquetInsertion JacquetSegments
open Langlands.MoeglinWaldspurger.Derivation Langlands.Classification.LeftCuspidalDerivative
open SmoothRep
open scoped Classical
universe u g r i o w t v k a l f q j z

/-- Coordinates identifying the two packet members and the unpacked induction
with objects in one tower of classical groups. The tail is the induction of `D`. -/
structure JacquetProduct {U : Type j} (N : ℕ → Module.End ℕ (U →₀ ℕ)) (a b : U)
    (d k s : ℕ) (X Y : StarMember.{g,r,i,o}) (I : SmoothRep.{0,g,z} ℂ X.group.X) where
  p : ℕ
  [prime : Fact p.Prime]
  F : PadicField.{f} p
  P : F.TopologicalData
  ρ : P.CuspidalDatum.{max f q,f}
  x : ℝ
  off : ℤ
  offset : 2 * (x + (off : ℝ)) + (d : ℝ) = 1
  G : ℕ → LocalGroup.{f}
  [ng : ∀ n, NonarchimedeanGroup (G n).X]
  line : Line F P ρ x G U
  n : ℕ
  D : GLObject.{f,q} F P n
  finite : letI := P.topology; D.HasFiniteLength
  π : GroupObject.{f,q} G (powerRank ρ.rank k (powerRank ρ.rank s n))
  start : π.IsIrreducible
  last : (line.induce n D).IsIrreducible
  source : line.name _ (irreducibleIsoClass π start) = a
  target : line.name _ (irreducibleIsoClass _ last) = b
  bound : ℕ
  fits : powerRank ρ.rank k (powerRank ρ.rank s n) ≤ bound
  reads : line.Reads bound N (fun e => d ≤ e ∧ e ≤ d+2*s ∧ e % 2 = d % 2)
  large : (G (powerRank ρ.rank k (powerRank ρ.rank s n))).X ≃ₜ* X.group.X
  small : (G n).X ≃ₜ* Y.group.X
  first : π.representation.Equiv (X.rep.representation.comp large.toMonoidHom)
  tail : (line.induce n D).representation.Equiv (Y.rep.representation.comp small.toMonoidHom)
  full : Representation.Equiv (I.representation.comp large.toMonoidHom)
    (line.induce _ (JacquetWord.product F P ρ x D off k s)).representation

namespace JacquetProduct

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p' : B.Presentation y} {A : JacquetRank c.T p'}
    {cat : BlockTraceCatalog B} {o' : (B.packet p'.residual).Occ} {N : p'.Counts}
    {Q : StarSource (A.inducing cat) S o'}

omit [DecidableEq W] in
/-- The smaller HNT head, with labels and tempered part read in the original
coordinates. This only needs equality of the chosen data, not the markings. -/
theorem smaller (M : A.Selected R N Q) (hb : b.X.D = M.Y) (hρ : Q.ρ = c.mark.ρ) :
    S.IsStandardModule (b.X.D.ambient.packet.label b.X.D.ambient.occ)
      (Q.m₀.hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b)
      (c.X.D.residual.packet.label c.X.D.residual.occ) := by
  rw [hb]
  have H := M.mark.hnt.isStandardModule
  rw [M.head, M.line, M.factors, M.residual, hρ] at H
  exact H

/-- The insertion model at the specified smaller member, identified with the
ordered negative product at index zero. -/
def Realized (c b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) {T : JacquetTable B W} (L : JacquetRun T C.ρ)
    (m : HalfMultisegment Λ) (δ : Λ) (k s : ℕ) : Prop :=
  ∃ P : Model.{g,r,l,z,j} S c.X.D.ambient.group (b.X.D.ambient.packet.label b.X.D.ambient.occ)
      (c.X.D.residual.packet.label c.X.D.residual.occ)
      (m.hnt c.mark.ρ c.X.D.factors.a c.X.D.factors.b) δ C.d k s,
    Nonempty (JacquetProduct.{g,r,i,o,f,q,_,z} L.N c.ambientClass b.ambientClass C.d k s
      c.X.D.ambient b.X.D.ambient (P.Y 0))

/-- Transfer the injection between the two induced models to an embedding in
`JacquetWord.product`. The absence of the GL line ensures the two labels differ. -/
theorem embedding (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (M : A.Selected R N Q) (hb : b.X.D = M.Y) (hρ : Q.ρ = c.mark.ρ)
    (L : JacquetRun T C.ρ) (δ : Λ) (k s : ℕ) (hk : 0 < k)
    (labels : c.mark.ρ = δ → c.X.block = C.ρ)
    (empty : ∀ e, (c.X.block,e) ∉ c.X.φ₀)
    (parts : c.mark.hnt.m₀ = Q.m₀ + removed δ C.d k s) (below : Below δ C.d Q.m₀)
    (model : Realized.{u,g,r,i,o,w,t,v,k,a,l,f,q,j,z} c b C L Q.m₀ δ k s) :
    Nonempty (JacquetEmbedding.{f,q,_} L.N c.ambientClass b.ambientClass C.d k s) := by
  obtain ⟨P,⟨Z⟩⟩ := model
  have diff : c.mark.ρ ≠ δ := by
    intro he
    apply empty C.d
    rw [labels he]
    exact C.mem C.d le_rfl C.dt rfl
  have big := c.mark.hnt.isStandardModule
  rw [parts] at big
  obtain ⟨m,hm⟩ := insert _ _ _ _ δ c.mark.ρ C.d k s _ _ C.hd hk diff below big (smaller M hb hρ) P
  let _ := Z.prime
  let _ := Z.ng
  refine ⟨⟨Z.p,Z.F,Z.P,Z.ρ,Z.x,Z.off,Z.offset,Z.G,Z.line,Z.n,Z.D,Z.finite,
    Z.π,Z.start,Z.last,Z.source,Z.target,Z.bound,Z.fits,Z.reads,?_⟩⟩
  exact ⟨ofHom (Z.full.toIntertwiningMap.comp ((pullbackMap Z.large m).comp Z.first.toIntertwiningMap)),
    Z.full.injective.comp (hm.comp Z.first.injective)⟩

end JacquetProduct
end Langlands.Endoscopy.CoTempered
