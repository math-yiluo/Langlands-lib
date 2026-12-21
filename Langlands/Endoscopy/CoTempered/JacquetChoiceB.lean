import Langlands.Endoscopy.CoTempered.JacquetChoice
import Langlands.Endoscopy.CoTempered.PairShapeChange

/-! # The case (b) lift at the chosen inducing occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet StandardParameter
open Langlands.LocalFactor CommonClosure JacquetSegments JacquetInsertion
open scoped Classical
universe u g r i o w t v k a l h f q j z
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {A : JacquetRank c.T p} {cat : BlockTraceCatalog B} {N : p.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing} {δ : Λ}

namespace JacquetChoice

/-- The lift required by case (b) of §7.5 at the specified inducing occurrence.
The parameter change comes from the ordinary complement on the line of `C.ρ`, and
the marked members from the same-type comparison, at the derivative of order `m - 1`. -/
def starLiftB (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v})
    (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (direct : DirectSumLStatement.{u})
    (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (P : JacquetChoice c C T Z A N Q δ (C.m - 1) 0)
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}
    (hb : C.CaseB) (prev : T.Previous)
    (comp : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} P D))
    {r₁ r₂ : W → ℕ}
    {ρ : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r₁ z)}
    {ρ' : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r₂ z)}
    (L : JacquetOrdinary.OnLine c δ C.ρ ρ)
    (same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ)
    (temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩))
    (hχ : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
      (associatedArtinRep c.X.D.factors.ψ₀) ρ (initialStrings c.X.φ₀))
    (hχ' : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep A.ψ₀) ρ'
      (initialStrings (JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m)))
    (hρ : ∀ z ∈ JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m,
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1))) :
    StarLiftB.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D Z.occ where
  b := P.b
  E := P.E
  target := P.target
  change := StarChangeB.ofPairShape (X := c.X.D) (Y := P.b.X.D) A.ψ₀ A.φπ₀ P.factors
    C.hd (Nat.sub_le _ _) hb.2.2.1 hχ hχ' hρ
    (L.split matchWeil direct ordinary C.hd (Nat.sub_pos_of_lt hb.2.2.1) P.parts same temp)
  dim := fun z _ => congrFun P.dim z.1
  label := P.label
  residual := P.residual
  generator := P.generator
  same := P.same
  marks := fun good => by
    obtain ⟨H⟩ := comp good
    obtain ⟨M, M', -, hB⟩ :=
      P.marks applyMarks word insert H (Nat.sub_pos_of_lt hb.2.2.1) L.labels
    exact ⟨M, M', hB hb rfl rfl prev⟩

/-- Under the hypotheses of `JacquetChoice.starLiftB`, the case (b) lift exists. -/
theorem liftB (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v})
    (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (direct : DirectSumLStatement.{u})
    (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (P : JacquetChoice c C T Z A N Q δ (C.m - 1) 0)
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}
    (hb : C.CaseB) (prev : T.Previous)
    (comp : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} P D))
    {r₁ r₂ : W → ℕ}
    {ρ : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r₁ z)}
    {ρ' : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r₂ z)}
    (L : JacquetOrdinary.OnLine c δ C.ρ ρ)
    (same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ)
    (temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩))
    (hχ : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
      (associatedArtinRep c.X.D.factors.ψ₀) ρ (initialStrings c.X.φ₀))
    (hχ' : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep A.ψ₀) ρ'
      (initialStrings (JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m)))
    (hρ : ∀ z ∈ JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m,
      SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1))) :
    Nonempty (StarLiftB.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D Z.occ) :=
  ⟨P.starLiftB applyMarks word insert matchWeil direct ordinary hb prev comp L same temp
    hχ hχ' hρ⟩

end JacquetChoice
end Langlands.Endoscopy.CoTempered
