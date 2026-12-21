import Langlands.Endoscopy.CoTempered.JacquetSegments
import Langlands.Endoscopy.CoTempered.JacquetRank
import Langlands.Endoscopy.CoTempered.InitialFamilySum

/-! # The ordinary summand from the segments of the inducing standard modules -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter
open Langlands.LocalFactor CommonClosure JacquetSegments
open scoped Classical
universe u g r i o w t v k a l

namespace JacquetOrdinary
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)

/-- Ordinary piece in the prescribed basis of the larger standard module. -/
abbrev piece (j : HalfSegment Λ) : Piece c.X.D.factors.F c.X.D.factors.E := ⟨_, c.mark.ordinary.segment j⟩

/-- The retained ordinary parameter in common field coordinates. -/
def Retained (m : HalfMultisegment Λ) {n : ℕ}
    (φ : LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) n) : Prop :=
  ∃ x : Piece c.X.D.factors.F c.X.D.factors.E, SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue x) ∧
    Realizes φ (x ::ₘ paired c.X.D.factors.lift (m.map (piece c)))

/-- Actual block comparisons on the removed segments, in both directions of twist. -/
def SegmentBlocks (m : HalfMultisegment Λ) (b : W) {r : W → ℕ}
    (ρ : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r z)) : Prop :=
  ∀ j ∈ m, SimConj (pieceValue (piece c j)) (shapeBlock c.X.D.factors.F c.X.D.factors.E ρ (label b j)) ∧
    SimConj (pieceValue ⟨_,reflect c.X.D.factors.lift (piece c j).2⟩) (shapeBlock c.X.D.factors.F c.X.D.factors.E ρ (reflected b j))

end JacquetOrdinary
open JacquetOrdinary

/-- Compatibility of ordinary parameters on a smaller presentation, and construction
of the complementary ordinary summand from the change of standard multisegment. -/
def JacquetOrdinaryStatement : Prop :=
  DirectSumLStatement.{u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok),
    let Z := c.X.D.factors
    (∀ {y : Key K} {q : B.Presentation y} (A : JacquetRank c.T q)
      {cat : BlockTraceCatalog B} {d : (B.packet q.residual).Occ}
      (Q : StarSource (A.inducing cat) S d),
      Q.m₀ ≤ c.mark.hnt.m₀ →
      (∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ) →
      SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩) →
      Retained c Q.m₀ A.φπ₀) ∧
    ∀ (δ : Λ) (b : W) (d k s : ℕ) (m : HalfMultisegment Λ) {n : ℕ}
      (φ : LRep nonarchimedean (weilSubgroup Z.F Z.E) n) {r : W → ℕ}
      (ρ : ∀ z, LRep nonarchimedean (weilSubgroup Z.F Z.E) (r z)),
      2 ≤ d → 0 < k → c.mark.hnt.m₀ = m + removed δ d k s →
      Retained c m φ → SegmentBlocks c (removed δ d k s) b ρ →
      ∃ (n' : ℕ) (Q : LRep nonarchimedean (weilSubgroup Z.F Z.E) n'),
        IsBlockSum Z.φπ₀ φ Q ∧ InitialFamilyShape Z.F Z.E Q ρ (pairs b d k s)

end Langlands.Endoscopy.CoTempered
