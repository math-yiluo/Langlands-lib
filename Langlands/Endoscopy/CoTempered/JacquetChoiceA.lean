import Langlands.Endoscopy.CoTempered.JacquetChoice

/-! # Lifting a full Jacquet string to the smaller packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne JacquetSegments JacquetGamma
open scoped Classical
universe u g r i o w t v k a l h f q j z
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W} {δ : Λ}

/-- The common Weil representatives for case (a), the original Arthur
presentation and the two cuspidal lines. The ordinary parameter change is
constructed separately from the removed segments. -/
structure JacquetBasisA (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (δ : Λ) where
  σ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) c.X.D.factors.h
  τ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) c.X.D.factors.h
  m : W → ℕ
  ρ : ∀ b, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (m b)
  conjugate : τ = match c.X.D.factors.lift with
    | none => σ
    | some s => s.conjugateL σ
  trivial : ∀ x : SL₂, σ.val (1,x) = 1
  first : ∀ x : SL₂, τ.val (1,x) = 1
  second : ∀ b (x : SL₂), (ρ b).val (1,x) = 1
  gl : InitialGLShape c.X.D.factors.F c.X.D.factors.E
    (associatedArtinRep c.X.D.factors.conjugateGL) τ c.X.D.b
  arthur : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
    (associatedArtinRep c.X.D.factors.ψ₀) ρ (initialStrings c.X.φ₀)
  infinitesimal : Infinitesimal c.X.D.factors
  temp : TemperedL σ
  temp' : TemperedL (ρ C.ρ)
  self : IsConjugateSelfDual (match c.X.D.factors.lift with
    | none => ConjugationData.untwisted _
    | some z => z.lData) σ.val
  simple : (matrixObject (σ.val.comp (MonoidHom.inl _ SL₂))).IsIrreducible
  label : matrixConstituents (σ.val.comp (MonoidHom.inl _ SL₂)) = {c.blocks.basis c.X.block}
  line : JacquetOrdinary.OnLine c δ C.ρ ρ

/-- The full change in the ordinary parameter gives the gamma models at both
ranks, including the identification of the resonance label. -/
def JacquetBasisA.models (H : JacquetBasisA c C δ) (sum : InitialFamilySumStatement.{u,w})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (Y : StarCaseData.{u,g,r,i,o,w} W)
    {n : ℕ} (ψ : ARep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n)
    (φ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n)
    (factors : Y.D.factors = { c.X.D.factors with n := n, ψ₀ := ψ, φπ₀ := φ })
    (arthur : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
      (associatedArtinRep ψ) H.ρ (initialStrings Y.φ₀))
    (Δ : Multiset (W × ℤ × ℕ))
    (standard : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E φ H.ρ Δ)
    (infinitesimal : Infinitesimal Y.D.factors)
    (split : ∃ (r : ℕ) (P : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) r),
      IsBlockSum c.X.D.factors.φπ₀ φ P ∧ InitialFamilyShape c.X.D.factors.F c.X.D.factors.E P H.ρ
        (pairs C.ρ C.d C.m ((C.t-C.d)/2))) : ModelsA c.X Y C := by
  rw [pairsA C] at split
  let kQ := split.choose
  let P := split.choose_spec.choose
  have h := split.choose_spec.choose_spec
  let J : SplitA c.X Y C := ⟨n,ψ,φ,factors,kQ,P,h.1,Δ,H.τ,H.m,H.ρ,H.first,H.second,H.gl,H.arthur,
    arthur,standard,h.2,H.infinitesimal,infinitesimal⟩
  refine J.models sum ⟨H.σ,?_,H.trivial,H.temp,H.temp',?_,?_,H.simple,H.line.simple,?_⟩
  · have hc := H.conjugate
    change H.τ = _
    generalize c.X.D.factors.lift = q at hc ⊢
    cases q <;> exact hc
  · have hs := H.self
    generalize c.X.D.factors.lift = q at hs ⊢
    cases q <;> exact hs
  · have hs := H.line.self
    generalize c.X.D.factors.lift = q at hs ⊢
    cases q <;> exact hs
  · exact (matchWeil c.blocks.basis H.simple H.line.simple H.label H.line.target).trans eq_comm

namespace JacquetChoice
variable {y : Key K} {p : B.Presentation y} {Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L}
    {A : JacquetRank c.T p} {cat : BlockTraceCatalog B} {N : p.Counts}
    {Q : StarSource (A.inducing cat) S Z.inducing}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L}

private theorem none_of_heq {α β : Type i} (he : α = β) {x : Option α}
    (hx : HEq x (none : Option β)) : x = none := by
  subst β
  exact eq_of_heq hx

/-- Lift the derivative at the full bottom multiplicity and all higher
single steps. It suffices to provide the ambient comparison in good type. -/
theorem liftA (P : JacquetChoice c C T Z A N Q δ C.m ((C.t-C.d)/2)) (ha : C.CaseA)
    (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v}) (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (comp : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} P D))
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (H : JacquetBasisA c C δ)
    (same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ)
    (temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩))
    (arthur : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
      (associatedArtinRep A.ψ₀) H.ρ (initialStrings P.b.X.φ₀))
    (Δ : Multiset (W × ℤ × ℕ))
    (standard : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E A.φπ₀ H.ρ Δ)
    (infinitesimal : Infinitesimal P.b.X.D.factors) :
    Nonempty (JacquetLiftA.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D Z.occ) := by
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have split := H.line.split matchWeil direct ordinary (A := A) (Q := Q) C.hd hm P.parts same temp
  refine ⟨⟨P.b.X,.inl ⟨P.b,P.E,rfl,P.target⟩,P.dim,P.label,P.length,P.residual,P.generator,?_,
    H.models sum matchWeil P.b.X A.ψ₀ A.φπ₀ P.factors arthur Δ standard infinitesimal split⟩⟩
  by_cases hg : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)
  · obtain ⟨cmp⟩ := comp hg
    obtain ⟨M,M',asc,_⟩ := P.marks applyMarks word insert cmp hm H.line.labels
    have he := P.target
    generalize P.E.occ = τ at M' asc he
    subst τ
    exact .inr ⟨M,M',asc ha rfl rfl⟩
  · have hu := P.b.T.su
    rw [starGenerator, dite_eq_right (mt P.same.mpr hg)] at hu
    exact .inl ⟨hg,none_of_heq (congrArg StarMember.J P.b.T.ambient) hu⟩

end JacquetChoice
end Langlands.Endoscopy.CoTempered
