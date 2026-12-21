import Langlands.Endoscopy.CoTempered.StarRefined
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof

/-! # The two specializations in one refined model -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter MainDiagram PairedExtension
open scoped Classical
universe u g r i o t v k a l w h j m n

private theorem classWeight {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} (B : PacketTable.{t,v,k,i,g,r,o} K) (x : Key K)
    (hm : (B.packet x).MultiplicityFree) (d : (B.packet x).Occ) :
    weight B x ((B.packet x).toSupport d) ≠ 0 := by
  unfold weight
  rw [Finset.sum_eq_single d, ite_eq_left rfl]
  · exact (AddChar.val_isUnit _ _).ne_zero
  · intro b _ h
    exact ite_eq_right (fun eq => h (hm (congrArg Subtype.val eq)))
  · simp

private theorem moveInjective {a b : StarMember.{g,r,i,o}} (e : a = b)
    {I : Inducing.{g,r} a.group.X} {J : Inducing.{g,r} b.group.X} (hI : HEq I J)
    {A : I.act.IntertwiningMap I.act} {C : J.act.IntertwiningMap J.act} (hA : HEq A C)
    (hc : Function.Injective C) : Function.Injective A := by
  subst b
  cases eq_of_heq hI
  cases eq_of_heq hA
  exact hc

set_option maxHeartbeats 1400000 in
private theorem binaryInjective (one : OneBlockStatement.{t,v,k,i,g,r,o,a})
    {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {D : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} {p : B.Presentation x} {N : p.Counts} {y : N.Occ}
    {X : StarData.{u,g,r,i,o}} {T : StarKeyData X B p} {Λ : Type l}
    {S : StandardModules.{g,r,l} Λ} (M : StarMarked R S T N y)
    (paired : X.I.act.IntertwiningMap X.I.act)
    (op : HEq paired (R.blockOp p T.one T.j p.flipAll ((B.packet p.residual).toSupport y.1)).selfMap)
    (hn : PacketCoordinates.Normalized R p) : Function.Injective paired := by
  let c := (B.packet p.residual).toSupport y.1
  obtain ⟨unit, ⟨Z,nat,comp⟩, ext⟩ := hn c
  have hi := (PacketTable.Transfers.Operators.selfMap_bijective unit nat comp ext p.flipAll).1
  have bin := M.models.binary
  rw [M.inducing] at bin
  obtain ⟨smooth, hI⟩ := bin
  let J := PairedExtension.ind (R.blockModel p T.one T.j) (R.blockRep p T.j c) smooth
  let C := (R.blockOp p T.one T.j p.flipAll c).selfMap
  apply moveInjective (J := J) (C := C) T.ambient hI op
  let F := R.blockInd p T.one T.j c
  have eq := (one R p T.one T.j p.flipAll c).2.2
  intro x y he
  obtain ⟨f,rfl⟩ := F.surjective x
  obtain ⟨g,rfl⟩ := F.surjective y
  exact congrArg F (hi (F.injective ((eq f).symm.trans (he.trans (eq g)))))

set_option maxHeartbeats 2600000 in
theorem starRefined : StarRefinedStatement.{u,g,r,i,o,t,v,k,a,l,w,h,j,m,n} := by
  intro one dual regular V _ _ L K x p X T Λ S N y M paired op norm hm data
  have hi := binaryInjective one _ M paired op norm
  have hw := classWeight (L.table K) p.residual hm T.inducingOcc
  have hs := completeReducibility X.factors.F X.factors.E X.factors.n
  have hd := dual T (hs.2 _) (hs.1 _) M.ordinary.key M.ordinary.coord M.ordinary.φ
    M.ordinary.parameter _ M.ordinary.decomposes
  cases x with
  | mk G eq ψ =>
    subst K
    let := X.nonarchimedean
    obtain ⟨count, Y, ψ₁, middle, Q, C, E, sel, analytic⟩ := data
    obtain ⟨trivial, even, odd, opp, jac, P, w, _, _, μ, _, _, J, e₁, closed, flags,
      integral, c, hc, normalized, factors⟩ := sel
    let column := RefinedCompact.marked middle E trivial even odd opp jac μ J e₁ closed
      flags integral hc normalized factors
    refine ⟨column, count, ?_⟩
    have maximal : Function.Injective (E.F.maximal 0) := by
      rw [E.maxZero]
      apply (E.F.I.normalized_injective E.F.w E.maximal _).mpr
      intro f g h
      obtain ⟨x,rfl⟩ := E.binary.surjective f
      obtain ⟨y,rfl⟩ := E.binary.surjective g
      have hpair : E.M.paired (inducingClass L T) (E.binary x) =
          E.M.paired (inducingClass L T) (E.binary y) := by
        exact congrArg (E.M.atMaximal (inducingClass L T)) h
      rw [← E.packet, ← E.packet] at hpair
      exact congrArg E.binary (hi (E.binary.injective hpair))
    obtain ⟨⟨hy, block⟩, reflection, ⟨U, _, _, q₀, ⟨slices⟩⟩, adm, arrows, B, upper,
      ⟨P',Q',w₂,A,_,_,_,Z,ν,b,hclosed,conv,reg,reorder⟩, P₀,L₀,N₀,O,R,I,μ₀,n₂,τ₂,same,line⟩ := analytic
    exact E.paths regular hd hy block hw reflection maximal slices adm arrows B upper
      Z ν b hclosed conv reg reorder R I μ₀ τ₂ same line

end Langlands.Endoscopy.CoTempered
