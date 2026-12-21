import Langlands.Endoscopy.CoTempered.GoodPartReduction
import Langlands.Endoscopy.CoTempered.GoodPartKeysProof
import Langlands.Endoscopy.CoTempered.GoodPartCoordinatesProof
import Langlands.Endoscopy.CoTempered.GoodPartEndpointProof
import Langlands.Endoscopy.CoTempered.GoodPartLiftProof
import Langlands.Endoscopy.CoTempered.GoodPartMarkedProof
import Langlands.Endoscopy.CoTempered.GoodPartParameterProof

/-! # Comparing marked summands and cancelling their common gamma factors -/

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

private theorem ordinary_central (Q : StarMarked R S T N j) (P : RemovedParameters Q)
    (cat : BlockTraceCatalog B) {y : Key K} {K₁ : LocalGroup.{g}} {τ₁ : K₁.Irr.{g,r}}
    (L : TemperedLabel B y D.factors T.base τ₁) (hl : B.Presents L.key)
    (blocks : (B.P Q.ordinary.key).blocks = (B.P L.key).blocks +
      (centralPart P.d).map P.idx + (centralPart P.d).map (B.C.dualConj ∘ P.idx))
    (A : SegmentParameters S D.factors.lift) (hA : A.rep = Q.ordinary.segment)
    (hs : ∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation) :
    A.Standard Q.ordinary.φ (centralPart P.d) L.φ := by
  have hc : P.blocks.Compatible L.key L.coord.move := by
    apply P.blocks.compatible_of_subset Q.ordinary.coord L.coord cat P.compatible'
    intro b hb
    rw [blocks]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb)))
  have hψ : BlockParameters.AtKey L.key L.coord.move L.φ := by
    obtain ⟨ψ,hψ,h⟩ := L.parameter
    exact ⟨ψ,hψ,fun w t => h w t ((artinNorm D.factors.F D.factors.E).diagonal (L.coord.move w))⟩
  apply ((parameterSum _ _).2 hs Q.ordinary.φ).mpr
  intro w
  have ht (z : weilSubgroup D.factors.F D.factors.E × SL₂) :
      ((centralPart P.d).map fun s => character (P.blocks.piece (P.idx s)).2 z).sum =
        total ((centralPart P.d).map A.piece) z := by
    rw [total, Multiset.map_map]
    unfold SegmentParameters.piece
    rw [hA]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun s h => P.central s h z)
  have he := P.blocks.atKey_character P.ordinary P.compatible' Q.ordinaryAt w
  rw [blocks, Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add,
    ← P.blocks.atKey_character hl hc hψ w] at he
  simp only [Multiset.map_map, Function.comp_def, P.blocks.dual_character, ht] at he
  rw [Multiset.map_cons, Multiset.sum_cons]
  change character Q.ordinary.φ w = character L.φ w +
    total (paired D.factors.lift ((centralPart P.d).map A.piece)) w
  rw [paired_total, ← add_assoc]
  exact he

set_option maxHeartbeats 3000000 in
theorem goodPartImage (hγ : SumGammaStatement.{u,u}) (Q : StarMarked R S T N j)
    (P : RemovedParameters Q) (cat : BlockTraceCatalog B)
    (hs : ∀ {n : ℕ} (σ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) n),
      (matrixObject σ.val).representation.IsSemisimpleRepresentation)
    {y : Key K} {q : B.Presentation y} (h : GoodPart p q)
    (I : GoodPartInductions.{u,g,r,i,o,t,v,k,a,l,e,w} Q P q) :
    Nonempty (GoodPartImage.{u,g,r,i,o,t,v,k,a,l,e,w} Q P) := by
  have h₀ : S.IsStandardModule ((B.packet p.residual).label j.1) Q.hnt.m₀ Q.hnt.τ₀ := by
    have H := Q.hnt.standard₀
    rw [T.inducing] at H
    rw [← Q.inducing]
    exact H
  have hd := Q.hnt.tempered
  rw [T.residual] at hd
  have hstd := Q.standardAt
  rw [Q.ambient,N.preserves] at hstd
  obtain ⟨k,hk,pk,lift⟩ := goodPartLift R Q.realizes I.realizes h Q.ρ D.factors.a D.factors.b
    I.large I.small I.vertical I.unique j Q.hnt.m₀ Q.hnt.τ₀ T.residualOcc h₀ hd hstd
  obtain ⟨m,τ₁,L,C,h₁,hl,hblocks⟩ := I.standard k hk
  obtain ⟨shift,ht,s,c,ha,hc,htemp,hsm,pa,pc⟩ := lift m τ₁ h₁ C
  obtain ⟨coord⟩ := goodPartCoordinates T cat h I.z I.temp I.odd
  obtain ⟨A,hA,tw⟩ := segmentFormula S D.factors.lift Q.ordinary.weil Q.ordinary.segment P.segments
  have hπ := Q.ordinaryStandard A hA
  rw [shift] at hπ
  have hτ := ordinary_central Q P cat L hl (hblocks ht) A hA hs
  obtain ⟨degree,le,φ,β,hφ,hB,hseg,num,den,germ,zero⟩ := goodPartParameter hγ T cat h
    P.presents I.presents coord P.blocks P.compatible A P.L P.G m L.φ Q.ordinary.φ
    P.removed tw (P.strings A hA) hτ hπ hs
  unfold SegmentParameters.Standard SegmentParameters.piece at hφ
  unfold SegmentParameters.piece at hseg
  rw [hA] at hφ hseg
  obtain ⟨X,U,Y,hX,hbase,hkey,hocc,hρ,hm,hK,hτ₁,hord,hparam,hweil,hsegment,hv,ho,heq⟩ :=
    goodPartMarked Q cat h I.same I.temp coord φ I.realizes ⟨k,s⟩ c pa pc m (S.positive P.d)
      τ₁ L shift h₁ htemp hsm hφ germ
  let A₀ := I.vertical.inducing.Y.swap
  let A₁ := I.vertical.ambient.Y.swap
  refine ⟨⟨y,q,h,h.pure,⟨A₀.φ,A₀.tempered,A₀.swapped⟩,⟨A₁.φ,A₁.tempered,A₁.swapped⟩,
    I,⟨k,s⟩,c,m,τ₁,L,C,?_,?_,shift,ht,hc,?_,?_,pc,coord,φ,β,hB,hseg,num,den,X,U,Y,
    hX,hbase,hkey,hocc,hρ,hm,hK,hτ₁,hord,hparam,hweil,hsegment,?_,?_,hv,ho,?_,?_,heq⟩⟩
  · rw [Q.inducing]; exact hk
  · rw [Q.ambient,N.preserves]; exact ha
  · rw [Q.inducing]; exact pk
  · rw [Q.ambient]; exact pa
  · rw [hX]; exact degree
  · rw [hX]; exact le
  · rw [hX]; exact germ
  · rw [hX]; exact zero

set_option maxHeartbeats 1200000 in
theorem goodPartReduction : GoodPartReductionStatement.{u,g,r,i,o,t,v,k,a,l,e,w} := by
  intro hγ V _ _ K B x p D T J R Λ S N j Q P hRange cat hs general endpoint
  obtain ⟨u,y,_,_,_,_,good,_,blocks,_,del,h⟩ := goodPartKeys B hRange p T.one T.j
  rcases h with ⟨hu,hy,_,hb⟩ | ⟨q,_,hq⟩
  · have one := T.adim.symm.trans hb
    have dim : B.C.dimension (Finset.univ.val.map (B.P p.residual).block) = 0 := by
      rw [← good,B.degree,hu]
      rfl
    have empty : (B.P u).blocks = 0 := by
      rw [good]
      exact blocks_eq_zero_of_dimension_eq_zero (B := B) _ dim
    rw [empty,zero_add] at blocks
    obtain ⟨E⟩ := endpoint y del hy blocks one dim
    exact .inr ⟨one,dim,goodPartEndpoint Q P cat del one dim E hs⟩
  · obtain ⟨I⟩ := general q hq
    exact .inl (goodPartImage hγ Q P cat hs hq I)

end Langlands.Endoscopy.CoTempered
