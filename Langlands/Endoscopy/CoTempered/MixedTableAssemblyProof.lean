import Langlands.Endoscopy.CoTempered.MixedTableAssembly

/-! # Assembling the two mixed table comparisons -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Packet ECR MixedReplacement MixedEndpoint
open MixedTableScope MixedProjection MixedTop
open scoped Classical
universe u g r i o w t v k a l h₀ f s₀

/-- Two indices in the family of a third index are in the same family. -/
private theorem upFamily {Q : Type t} {G H J : Index Q} (h : G.SameFamily J)
    (e : H.SameFamily J) : G.SameFamily H := by
  cases G <;> cases H <;> cases J <;> simp_all [Index.SameFamily]

/-- Membership in a family with fixed degree parity passes from the residual
key of a presentation to the presented key: the family is preserved and the
degree grows by twice the total GL degree. -/
private theorem upPresentation {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K}
    (p : B.Presentation x) {G : Index (Quadratic V)} (h : Within G p.residual.G) : Within G x.G := by
  refine ⟨upFamily h.1 p.same, h.2.trans ?_⟩
  rw [p.balance]
  omega

set_option maxHeartbeats 5800000 in
/-- Proof of `MixedTableAssemblyStatement`: surjectivity of a duality given by
the inverse of a permutation, and the assembly of `MixedTableModel.Data` on the
selection input from the selection-table, ambient and positive statements. -/
theorem mixedTableAssembly : MixedTableAssemblyStatement.{u,g,r,i,o,w,t,v,k,a,l,h₀,f,s₀} := by
  intro V grp top K B
  constructor
  · intro Jd U act M π
    obtain ⟨⟨H,τ⟩,eq⟩ := U.symm.surjective ⟨M,π⟩
    rw [act] at eq
    obtain ⟨he,hπ⟩ := Sigma.mk.inj eq
    subst H
    exact ⟨τ,eq_of_heq hπ⟩
  intro table positive repl endpoint ambient bounded projection W dec E fld topE T Hj Ω G I sys prev
    J Λ S R ok c C dual hρ hg x y z p N q H h L A d D P hc fixed same seg rows
  obtain ⟨build,select⟩ := table bounded projection T Hj Ω G I sys
  obtain ⟨Z⟩ := select D hc seg
  refine ⟨Z,?_⟩
  intro sel
  have reads : Reads (T := T) Z.tail.scope := Z.sameScope.symm ▸ sys.reads
  have ext : Agrees (T := T) rows.ext A.V (cut (keep (B := B) G) I) := by
    intro j
    have inside : keep G (rows.ext.occ j).code := by
      apply (Z.mem _).mp
      rw [Z.sameScope]
      exact (sys.family _).mpr (upPresentation h D.base)
    rw [(Z.laws C.d).inside I _ inside]
    exact rows.standard j
  have base : Agrees (T := T) D.fiber A.F (cut (keep (B := B) G) I) := by
    rw [same]
    exact Z.standard
  refine ⟨⟨?_,?_,rows.duality,rows.amb,rows.inputs,rows.ext,rows.one,rows.single,rows.good,
    rows.old,rows.new,rows.move,rows.erase,rows.keep,rows.added,reads,base,ext,Z.support,?_,?_⟩⟩
  · intro v
    exact D.run.U.eq_symm_apply.mp (by rw [Z.inverse,rows.residual])
  · intro v
    have pull (π) : D.run.U.symm ⟨(B.P y).group,π⟩ = ⟨(B.P x).group,P.dual π⟩ := by
      rw [D.source]
      exact Sigma.ext (B.unique ((B.group_eq y).trans (rows.same.trans (B.group_eq x).symm)))
        (rows.duality π).symm
    exact D.run.U.eq_symm_apply.mp (by rw [pull,rows.ambient])
  · intro off C' hρ' hd ht hm hc'
    obtain ⟨seg'⟩ := rows.enlarged off C' hρ' hd ht hm hc'
    exact build C' (rows.amb.dual c.y.2) ((sys.family _).mpr (upPresentation c.pres D.start))
      ((ambient rows.amb).param _) hc' seg'
  · intro he ht
    have sep : ∀ ψ, SeparatesAt Z.tail.scope.spectrum.system ψ := by
      rw [Z.sameScope]
      exact sys.sep
    have raw : Nonempty (MixedTableAssembly.Line A T Z.tail.scope G I D.fiber) := by
      rw [Z.sameScope]
      exact rows.positive he ht
    obtain ⟨Y⟩ := raw
    apply positive repl endpoint A Z.input sel G rows.ext hc fixed Z.mem Z.laws sep prev Z.outside reads ext
    exact ⟨Y.Y,Y.full,Y.bottom,congrArg (cut (keep (B := B) G)) Y.positive,Y.inner,Y.outer,
      D.base,Y.outerGroup,Y.branching,Y.bound,Y.pair,Y.even,Y.commute,Y.split⟩

end Langlands.Endoscopy.CoTempered
