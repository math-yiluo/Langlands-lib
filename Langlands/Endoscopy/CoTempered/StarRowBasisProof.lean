import Langlands.Endoscopy.CoTempered.StarRowBasis
import Mathlib.Logic.Equiv.Fintype

/-! # Extending a finite collection of Weil labels -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
open Langlands.LocalFactor CommonClosure
open scoped Classical
universe u g r i o w t v k a l s n f j₁ b e j m z q

/-- A bijection `W ≃ Y` can be modified to agree with a given embedding
`W ↪ Y` on one point and on the image of a finite family. -/
private theorem completeOn {W : Type w} {Y : Type u} {I : Type i} [Fintype I]
    (e : W ≃ Y) (b : W ↪ Y) (x : W) (label : I → W) :
    ∃ a : W ≃ Y, a x = b x ∧ ∀ j, a (label j) = b (label j) := by
  classical
  let F := insert x (Finset.univ.image label)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun j : F => e j) (fun j : F => b j)
    (e.injective.comp Subtype.val_injective) (b.injective.comp Subtype.val_injective)
  exact ⟨e.trans σ,hσ ⟨x,by simp [F]⟩,fun j =>
    hσ ⟨label j,Finset.mem_insert_of_mem (Finset.mem_image_of_mem label (Finset.mem_univ j))⟩⟩

set_option maxHeartbeats 5000000 in
theorem starRowBasis : StarRowBasisStatement.{u,g,r,i,o,w,t,v,k,a,l,s,n,f,j₁,b,e,j,m,z,q} := by
  intro V _ _ L G U Λ S A W dec eqv rows c h co
  have names : Nonempty (W ≃ (c.X.D.factors.place c.T.base).Label) := by
    rw [c.inRange.2.1.1]
    exact eqv
  obtain ⟨names⟩ := names
  obtain ⟨a,ha,hl⟩ := completeOn names c.blocks.basis c.X.block c.blocks.label
  let R : StarCaseRealization c.X c.T :=
    { c.blocks with
      basis := a.toEmbedding
      gl := c.blocks.gl.trans (congrArg (fun v => ({v} : Multiset _)) ha.symm)
      weil := fun j => (hl j).trans (c.blocks.weil j) }
  let c' := { c with blocks := R }
  obtain ⟨H⟩ := rows c' a.surjective h co
  let D := H.exchange
  refine ⟨⟨H.P,H.T,H.previous,⟨D.swap,D.trace,D.good,D.name,D.reads,D.weil,D.component⟩,
    H.basis,H.fixed,H.middle,?_⟩⟩
  intro Z hi hr hj hk hg hπ
  let Z' : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,s} R H.T.L :=
    ⟨Z.I,Z.row,Z.dual,Z.assigned,Z.good,Z.index,Z.label,Z.generator,Z.basis,Z.fixed,Z.middle⟩
  have B := H.lifts Z' hi hr hj hk hg hπ
  refine ⟨?_,B.first,?_,?_,?_⟩
  · intro hA
    obtain ⟨I,⟨O⟩,same⟩ := B.initial hA
    let J : InitialTableInputs.{u,g,max g r,i,o,w,t,v,k,a,l,s,q} c H.P H.T Z :=
      ⟨I.A,I.D',I.I,I.res,I.seg,I.dual,I.even,I.expansion,I.standard,I.zero,I.rankOne⟩
    refine ⟨J,⟨⟨O.row,O.presented,O.tempered,O.f,O.inducing,O.attached⟩⟩,?_⟩
    intro good
    obtain ⟨K⟩ := same good
    let E := K.E
    exact ⟨⟨⟨E.row,E.assigned,E.good,E.index,E.generator,E.base,E.keeps,E.inserts,
      E.label,E.faithful,E.fixed,E.middle⟩,K.aubert,K.good,K.residual,K.label,K.faithful,K.f,
      K.weil,K.inducing,K.ambient,K.emb,K.opposite,K.half,K.zero,K.rankOne⟩⟩
  · intro hn C hc τ ht hp
    obtain ⟨E⟩ := B.even hn C hc τ ht hp
    exact ⟨⟨E.Y,E.target,E.dim,E.label,E.length,E.residual,E.generator,E.marks,E.models⟩⟩
  · intro hn C hc τ ht hp
    obtain ⟨E⟩ := B.odd hn C hc τ ht hp
    exact ⟨⟨E.b,E.E,E.target,E.change,E.dim,E.label,E.residual,E.generator,E.same,E.marks⟩⟩
  · intro hn C hc
    obtain ⟨E⟩ := B.mixed hn C hc
    refine ⟨⟨E.x,E.y,E.z,E.p,E.N,E.occ,E.q,E.H,E.h,E.counts,E.dual,E.fixed,E.glFixed,E.X,
      E.expansion,E.T,E.mark,E.paired,E.operator,E.column,E.paths,E.gl,E.types,E.residual,
      E.generator,E.degree,E.models,?_⟩⟩
    intro F good
    obtain ⟨K⟩ := E.same F good
    exact ⟨⟨K.Y,K.diag,K.T,K.s,K.norm,K.paired,K.move,K.inverse,K.i₀,K.inducing,K.coord,
      K.erase,K.M,K.duality,K.labels,K.values,K.identify⟩⟩

end Langlands.Endoscopy.CoTempered
