import Langlands.Endoscopy.CoTempered.MixedLift
import Langlands.Endoscopy.CoTempered.MixedAuxiliaryProof
import Langlands.Endoscopy.CoTempered.MixedBranchProof
import Langlands.Endoscopy.CoTempered.MixedMarkedProof
import Langlands.Endoscopy.CoTempered.MixedProductsProof
import Langlands.Endoscopy.CoTempered.MixedStandardProof
import Langlands.Endoscopy.CoTempered.MixedInsertionProof
import Langlands.Endoscopy.CoTempered.StarShapeProof
import Langlands.Endoscopy.Classification.MultiplicativeActionProof
import Langlands.Endoscopy.Parameter.CompleteReducibilityProof

/-! # A lift on the actual marked inducing occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedEndpoint
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open ECR.NegativePacking MixedStandard MainDiagram PairedExtension
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f j₁ z₂ uc ul b₁ e₁ j₂ m₁ s₁

namespace MixedLift

private theorem occurrenceUnique {A : Type u} {G : Type g} [AddCommGroup G]
    {P : Packet.PairedPacket.{u,g,o} A G} {b d : P.Occ}
    (hm : P.multiplicity (P.label d) = 1) (e : P.label b = P.label d) : b = d := by
  obtain ⟨_,ha⟩ := Fintype.card_eq_one_iff.mp
    (show Fintype.card (P.Fiber (P.label d)) = 1 from hm)
  exact congrArg Subtype.val ((ha ⟨b,e⟩).trans (ha ⟨d,rfl⟩).symm)

private theorem selectedWeight {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} (B : PacketTable.{t,v,k,i,g,r,o} K) (x : Key K)
    (d : (B.packet x).Occ) (hm : (B.packet x).multiplicity ((B.packet x).label d) = 1) :
    weight B x ((B.packet x).toSupport d) ≠ 0 := by
  unfold weight
  rw [Finset.sum_eq_single d, ite_eq_left rfl]
  · exact (AddChar.val_isUnit _ _).ne_zero
  · intro b _ h
    apply ite_eq_right
    intro e
    exact h (occurrenceUnique hm (congrArg Subtype.val e))
  · simp

-- The refined diagram calculation follows StarRefinedProof, with the
-- weight argument restricted to the single inducing class above.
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
/-- The packet fiber need only be a singleton at the selected inducing member. -/
theorem refinedAtSelected :
  OneBlockStatement.{t,v,k,i,g,max g r,o,a} → ResidualDualityStatement.{u,g,max g r,i,o,t,v,k} →
  DiagramRegularityStatement.{g,max g r} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {K : Option (Quadratic V)} {x : Key K} {p : (L.table K).Presentation x}
    {X : StarData.{u,g,max g r,i,o}} {T : StarKeyData X (L.table K) p}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {N : p.Counts} {y : N.Occ}
    (M : StarMarked (L.ops K) S T N y) (paired : X.I.act.IntertwiningMap X.I.act),
    HEq paired ((L.ops K).blockOp p T.one T.j p.flipAll
      (((L.table K).packet p.residual).toSupport y.1)).selfMap →
    PacketCoordinates.Normalized (L.ops K) p → ((L.table K).packet p.residual).multiplicity (((L.table K).packet p.residual).label y.1) = 1 →
    StarRefinedAt.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁} L T M.hnt paired →
    ∃ C : StarColumn M.hnt paired, StarPathsAt.{u,g,max g r,i,o,t,v,k,a,b₁,e₁,j₂,m₁,s₁} L p T C.maps := by
  intro one dual regular V _ _ L K x p X T Λ S N y M paired op norm hm data
  have hi := binaryInjective one _ M paired op norm
  have hw := selectedWeight (L.table K) p.residual T.inducingOcc (by rw [M.inducing]; exact hm)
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

private theorem shapeAtBasis {Y : Type w} {F : StarFactors.{u}} {m n : Y → ℕ}
    {σ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (m b)}
    {ρ : ∀ b, LRep nonarchimedean (weilSubgroup F.F F.E) (n b)}
    (hm : m = n) (hρ : HEq σ ρ) {b : Y} {d : ℕ+} {j : ℕ}
    {A : ARep nonarchimedean (weilSubgroup F.F F.E) j}
    (hs : SimConj (fun t => (A.val t).val) (arthurBlock (ρ b) d 2)) :
    SimConj (fun t => (A.val t).val) (arthurBlock (σ b) d 2) := by
  subst n
  obtain rfl := eq_of_heq hρ
  exact hs

private theorem stepBounds (a j : ℕ) :
    a < a+2*(j+1) ∧ (a+2*(j+1)) % 2 = a % 2 := by omega

end MixedLift
open MixedLift

set_option maxHeartbeats 7200000 in
theorem mixedLift :
    MixedLiftStatement.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f,j₁,z₂,uc,ul,b₁,e₁,j₂,m₁,s₁} := by
  intro lem V grp top L K Λ S W inst ok c C hc packet range cat names dual hρ hg P N fixed
    real existence b size ρ H hm hr traces catalog norm H' z h' Z D I outside orders models
  let Q := fun (A : MixedSelect.Selected I)
    (M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ) =>
      M.b = b ∧ MixedProducts.First.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,u,f} A M
  have supply : ∀ (ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E)
        P.p.residual.G.degree),
      (∃ ψ₀, aClassOf ψ₀ = P.p.residual.ψ.val ∧ ∀ w d a,
        Matrix.trace (ψ₀.val ((w,d),a)).val = Matrix.trace
          (ψ.val ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)).val) →
      ∃ (A : MixedSelect.Selected I) (M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
        c C P.p N A.occ), M.dim = c.X.dim ∧ HEq M.ρ ρ ∧ M.ψ = ψ ∧ Q A M := by
    intro ψ param
    have selected := mixedSource.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} lem.independent L c C hc packet
      range cat P N real existence ψ param b size ρ I D.groupD D.tempD outside
      (fun A => ⟨(orders A).choose⟩)
    obtain ⟨A,M₀,_,_,source⟩ := selected
    obtain ⟨⟨φ,m,τ,Δ,coord,smaller,U,exchange,first,proj,allowed,stop,removed,rest,factors,tail,
      comp,induced,unique⟩,prod⟩ := orders A
    have E := mixedEmbedding.{u,g,r,i,o,w,t,v,k,a,l,h} I A outside
    let pack : MixedStandard.Packing.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁}
        c C b ((L.table K).group P.p.residual) (((L.table K).packet P.p.residual).label A.occ) m τ :=
      ⟨smaller,U,exchange,
        fun j l h => first j l h (E.1 (C.d+2*(j+1)) (stepBounds C.d j).1 (stepBounds C.d j).2).2,
        E.2.2 (U 0 (word (count C) (steps C+1))) proj,allowed,stop,removed,rest,factors,tail,
        comp,induced,unique⟩
    let M : MixedMember.Input.{u,g,max g r,i,o,w,t,v,k,a,l,max g r,y₁,z₁} c C P.p N A.occ :=
      { M₀ with
        φ := φ, b := b, size := size, m := m, τ := τ, pack := pack,
        dim := c.X.dim, ρ := ρ, Δ := Δ, coord := coord }
    exact ⟨A,M,rfl,HEq.rfl,source,rfl,prod⟩
  have aux := mixedAuxiliaryOfSource.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} lem.inducing lem.models
    lem.cancel starShape lem.tensor L c C hc P N fixed b ρ H hm hr traces catalog I Q supply
  obtain ⟨A,M,s,X,T,mark,paired,E,⟨line,first⟩,fac,kept,op,res,gen,key,occ,marked,shape,_⟩ := aux
  have atMark := models A M s X T mark paired E line first fac kept op res gen key occ marked shape
  have diagram := refinedAtSelected.{u,g,r,i,o,t,v,k,a,l,b₁,e₁,j₂,m₁,s₁}
    lem.one lem.residual lem.regular L mark paired op norm A.once' atMark.1
  obtain ⟨column,paths⟩ := diagram
  refine ⟨⟨P.x,P.y,z,P.p,N,⟨A.occ,s⟩,P.q,H',h',Z,dual,fixed,hg,X,E,T,mark,paired,op,column,paths,
    P.gl _,M.types,res,gen,P.degree,D,?_⟩⟩
  intro F good
  obtain ⟨second,U,⟨compare⟩,⟨table⟩⟩ := atMark.2 F good
  have hs := shapeAtBasis (F := c.X.D.factors) (σ := H.ρ) (ρ := ρ)
    (A := E.A) (b := C.ρ) hm hr shape
  exact mixedBranch.{u,g,max g r,i,o,w,t,v,k,a,l,h,max g r,y₁,z₁,f,j₁,z₂,uc,ul} mixedMarked
    lem.ambient mixedProducts mixedStandard mixedInsertion lem.split lem.hatted lem.block lem.operators
    (D.action mark.realizes F) I U A M E mark hc fixed F P.group fac res marked kept b H line hs
    first second compare table

end Langlands.Endoscopy.CoTempered
