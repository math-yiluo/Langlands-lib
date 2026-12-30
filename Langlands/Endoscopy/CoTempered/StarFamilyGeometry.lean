import Langlands.Endoscopy.CoTempered.StarFamilyPositions
import Langlands.Endoscopy.CoTempered.StarSegmentRank
import Langlands.Endoscopy.CoTempered.StarSupportRow

/-! # Sharing the cuspidal rank between the segment and transfer calculations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR ECR.DerivativeRank ECR.Spectrum Packet
open Packet.BlockProjection StarTableTests AubertLevi StarPrincipalRow
open GeneralLinear StarTableQuotient TableJacquetData
open scoped Classical
universe t v k i g r o a w u z b
set_option maxHeartbeats 3000000

namespace StarFamilyGeometry
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
  {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
  {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀}

/-- The geometric data at one rank, with the same reflected automorphism
in the support and segment calculations. -/
def Rank (T : F.TopologicalData) :
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (ρ : W),
      (GeneralLinear (D.rank ρ) F.Carrier ≃ₜ* GeneralLinear (D.rank ρ) F.Carrier) → Prop :=
  letI := T.topology
  fun D ρ a =>
    StarSegmentRows.Positions.{t,v,k,i,g,r,o,w,u} T D ρ 1 a ∧
    (∀ H H' L, D.levi H (D.rank ρ) H' = some L → ∀ τ : B.S.Irr H,
      (jacquet L ((B.Y.group H).model τ)).IsAdmissible) ∧
    ∀ H', ∃ H L, D.levi H (D.rank ρ) H' = some L ∧ ∃ b, D.SupportPositions ρ L a b

/-- Transfer on a shortening, specifying the ranks needed by the
recursive one-copy splittings through the predicate `use`. -/
def Transfer {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (U : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B)
    (M : TableLabels B W) (N : ℕ) (jac : W → ℕ → Jac B) (use : W → Prop)
    {σ : TableOcc B} {ρ : W} {d : ℕ} (C : TableShortening M σ ρ d) : Prop :=
  ∃ Z : Set (Case.{t,v,k,i,g,r,o,a,w,z,b} U M N jac),
    (∀ p ∈ Z, 1 < p.copies.card → use p.ρ ∧ 2 ≤ p.d ∧
      ∀ s : A (B.P p.x).I, (p.copies.filter fun j => s j ≠ 0).card = 1 →
        ∃ s', (B.P p.y).family.det s' = (B.P p.x).family.det s ∧
          Split U Z p.x p.y (jac p.ρ p.d) p.copies s s') ∧
    ∀ s, Split U Z σ.key C.key (jac ρ d)
      (Finset.univ.filter fun j => C.row.label j = (ρ,d)) s (project C.row.f s)

end StarFamilyGeometry

/-- Recover both geometric inputs from positions at the indicated ranks.
Only the label of the present segment needs an invariant cuspidal class. -/
def StarFamilyGeometryStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {W : Type w} [DecidableEq W]
    {U : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B} (O : U.Operators)
    {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{u} p₀} (T : F.TopologicalData),
    letI := T.topology
    ∀ (D : TableJacquetData B F.Carrier W) (M : TableLabels B W) (N : ℕ)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n F.Carrier) → Prop)
      (c : F.Carrier ≃+* F.Carrier) (hc : Continuous c) (hc' : Continuous c.symm),
    let a := fun b => dualAction (D.rank b) c hc hc'
    ∀ use : W → Prop, D.Tower → D.AttachedRank attached → D.SegAttached T.toLocalFieldData attached →
    (∀ b, use b → StarFamilyGeometry.Rank.{t,v,k,i,g,max u r,o,w,u} T D b (a b)) →
    (∀ (σ : TableOcc B) (ρ : W) (d : ℕ), 2 ≤ d → use ρ →
      (∀ X, attached ρ (D.rank ρ) X → attached ρ (D.rank ρ) (SmoothRep.pullback (a ρ) X)) →
      (∀ l, 1 < l → d-2 ≤ l → l ≤ d →
        StarSegmentRows.Positions.{t,v,k,i,g,max u r,o,w,u} T D ρ l (a ρ)) →
      StarFamilyPositions.Presentations.{t,v,k,i,g,r,o,a,w,u} O T D M N σ ρ d attached →
      StarFamilyLevi.Models.{t,v,k,i,g,max u r,o,a,w,u} O T D M N σ ρ d) ∧
    ∀ (jac : W → ℕ → Jac B) {σ : TableOcc B} {ρ : W} {d : ℕ}
      (C : TableShortening M σ ρ d),
      StarFamilyGeometry.Transfer.{t,v,k,i,g,max g u r,o,a,w,z,b} U M N jac use C →
      OrbitRow.{t,v,k,i,g,r,o,a,w,u,z,b} U D M N jac C

end Langlands.Endoscopy.CoTempered
