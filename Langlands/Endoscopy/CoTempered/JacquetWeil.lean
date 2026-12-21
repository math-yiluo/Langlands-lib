import Langlands.Endoscopy.CoTempered.JacquetOrdinary
import Langlands.Endoscopy.CoTempered.SegmentBlocks
import Langlands.Endoscopy.CoTempered.InitialWeilMatch

/-! # The Weil label and the two twists of the removed ordinary segments -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetOrdinary
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure JacquetSegments
open scoped Classical
universe u g r i o w t v k a l

/-- Convert the rectangular matrix criterion for equality of Weil labels
into simultaneous conjugacy of the corresponding matrix functions. -/
theorem conjugate {X : Type*} {m n : ℕ} {A : X → Matrix (Fin m) (Fin m) ℂ}
    {B : X → Matrix (Fin n) (Fin n) ℂ}
    (e : ∃ (U : Matrix (Fin n) (Fin m) ℂ) (V : Matrix (Fin m) (Fin n) ℂ),
      U * V = 1 ∧ V * U = 1 ∧ ∀ g, U * A g = B g * U) : SimConj A B := by
  obtain ⟨U,V,hu,hv,h⟩ := e
  have mn : m = n := by simpa using (Matrix.toLin'OfInv hv hu).finrank_eq
  subst n
  refine ⟨Equiv.refl _, ⟨U,V,hu,hv⟩, fun g => ?_⟩
  simpa using h g

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {r' : W → ℕ} {δ : Λ} {b : W}
    {ρ : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r' z)}

/-- The chosen cuspidal line and the parameter representative have the same
Weil label. Self-duality refers to the lift used in the standard module. -/
structure OnLine (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (δ : Λ) (b : W)
    {m : W → ℕ} (ρ : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (m z)) : Prop where
  source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis b}
  simple : (matrixObject ((ρ b).val.comp (MonoidHom.inl _ SL₂))).IsIrreducible
  target : matrixConstituents ((ρ b).val.comp (MonoidHom.inl _ SL₂)) = {c.blocks.basis b}
  self : IsConjugateSelfDual (match c.X.D.factors.lift with
    | none => ConjugationData.untwisted _
    | some z => z.lData) (ρ b).val

namespace OnLine

theorem labels (L : OnLine c δ b ρ) (e : c.mark.ρ = δ) : c.X.block = b := by
  apply c.blocks.basis.injective
  apply Multiset.singleton_inj.mp
  subst δ
  rw [← c.blocks.gl, ← c.mark.ordinary.marked, L.source]

theorem blocks (L : OnLine c δ b ρ) (matchWeil : InitialWeilMatchStatement.{u,w})
    {d k s : ℕ} {m : HalfMultisegment Λ} (parts : c.mark.hnt.m₀ = m + removed δ d k s) :
    SegmentBlocks c (removed δ d k s) b ρ := by
  have hτ : SimConj (fun w => (c.mark.ordinary.weil δ w).val) (fun w => ((ρ b).val (w,1)).val) :=
    conjugate ((matchWeil c.blocks.basis (c.mark.ordinary.simple δ) L.simple L.source L.target).mpr rfl)
  intro j hj
  have hj' : j ∈ c.mark.hnt.m₀ := by rw [parts]; exact Multiset.mem_add.mpr (.inr hj)
  have hδ : j.ρ = δ := by
    rcases Multiset.mem_add.mp hj with h | h
    · rw [(Multiset.mem_replicate.mp h).2]; rfl
    · rw [Multiset.mem_singleton.mp h]; rfl
  have ht : SimConj (fun w => (c.mark.ordinary.weil j.ρ w).val) (fun w => ((ρ b).val (w,1)).val) := by
    rw [hδ]; exact hτ
  refine ⟨c.mark.ordinary.segment_simConj hj' ht, c.mark.ordinary.segment_reflect_simConj hj' ht ?_⟩
  have hs := L.self
  generalize c.X.D.factors.lift = q at hs ⊢
  cases q <;> exact hs

/-- The ordinary complement, with its positive and reflected labels. -/
theorem split (L : OnLine c δ b ρ) (matchWeil : InitialWeilMatchStatement.{u,w})
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    {y : Key K} {q : B.Presentation y} {A : JacquetRank c.T q} {cat : BlockTraceCatalog B}
    {o' : (B.packet q.residual).Occ} {Q : StarSource (A.inducing cat) S o'}
    {d k s : ℕ} (hd : 2 ≤ d) (hk : 0 < k) (parts : c.mark.hnt.m₀ = Q.m₀ + removed δ d k s)
    (same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ)
    (temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩)) :
    ∃ (n : ℕ) (P : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n),
      IsBlockSum c.X.D.factors.φπ₀ A.φπ₀ P ∧
      InitialFamilyShape c.X.D.factors.F c.X.D.factors.E P ρ (pairs b d k s) := by
  obtain ⟨retain,add⟩ := ordinary direct c
  have sub : Q.m₀ ≤ c.mark.hnt.m₀ := by rw [parts]; exact Multiset.le_add_right _ _
  exact add δ b d k s Q.m₀ A.φπ₀ ρ hd hk parts (retain A Q sub same temp) (L.blocks matchWeil parts)

end OnLine
end Langlands.Endoscopy.CoTempered.JacquetOrdinary
