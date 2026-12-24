import Langlands.Endoscopy.CoTempered.MixedComponentEndpointRow
import Langlands.Endoscopy.CoTempered.MixedTableScope
import Langlands.Endoscopy.CoTempered.InitialShapeSplit

/-! # The standard characters at the split mixed endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset
open MixedTableScope
open scoped Classical
universe t v k i g r o w
namespace MixedColumns
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {A : MixedTail.Scope T.spectrum} {b : W} {d : ℕ}
    (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep)
    {x y X Z : Key K} (E : Fiber T.L x) (F : MixedHead.Family B x y)
    (U : Fiber T.L X) (P : MixedHead.Family B X Z) (j : (B.packet x).Occ)

/-- Data of the two standard inductions. On the upper group the infinitesimal
weights of the standard module are common to all its constituents. -/
structure Families where
  stripped : σ.val = E.occ j
  base : Agrees (T := T) E F Y.L
  higher : Agrees (T := T) U P Y.L
  anchor : (B.packet X).Occ
  mem : A.mem (U.occ anchor)
  extra : (U.occ anchor).param T.L = σ.val.param T.L + replicate 2 (b,d)
  rank : ℕ
  pos : 0 < rank
  family : y.G.SameFamily Z.G
  degree : Z.G.degree = y.G.degree + 2 * d * rank
  nonzero : 0 < y.G.degree
  infinitesimal : TableIrr B → Multiset (W × ℤ × ℕ)
  read : ∀ ξ : TableOcc B, infinitesimal ξ.code = initialStrings (ξ.param T.L)
  lengths : ∀ (ξ : TableOcc B) c n, (c,n) ∈ ξ.param T.L → 0 < n
  weights : ∀ (l : (B.packet X).Occ) (π : B.S.Irr (B.P Z).group),
    (P.standard l).factors π.val ≠ 0 → infinitesimal (tableFiber B (B.P Z).group π) =
      initialStrings ((U.occ l).param T.L) + initialStrings {(b,d)} + initialStrings {(b,d-2)}
  covered : ∀ (l : (B.packet X).Occ) (π : B.S.Irr (B.P Z).group),
    (P.standard l).factors π.val ≠ 0 → (B.group Z).Tempered π →
      ∃ ξ : TableOcc B, ξ.code = tableFiber B (B.P Z).group π

/-- Local induction and reciprocity hypotheses independent of the readings
of standard characters. -/
structure Inductions (q : TableIrr B) where
  bound : Y.weight (σ.val.param T.L + replicate 2 (b,d)) ≤ Y.cap
  split : ∃ u v : TableIrr B, u ≠ v ∧ Y.A (atom σ.val.code) u ≠ 0 ∧ Y.A (atom σ.val.code) v ≠ 0
  opposite : Y.R (atom σ.val.code) = Y.L (atom σ.val.code)
  exchange : Y.L (Y.A (atom σ.val.code)) = Y.A (Y.L (atom σ.val.code))
  unitary : ∀ u : TableIrr B, temp u → Pure temp (Y.A (atom u))
  inner : MixedEndpointRow.Quotient (B := B) (Y.B (atom q))
  N : SmoothRep.{0,g,r} ℂ (B.Y.group q.1).X
  reciprocity : ∀ u : TableIrr B, Y.A (atom σ.val.code) u ≠ 0 → ∀ y, T.jac b d (atom u) = atom y →
    ∃ z, y = tableFiber B q.1 z ∧
      ∃ j : ((B.Y.group q.1).model z).representation.IntertwiningMap N.representation, j ≠ 0
  negative : ∀ z : B.S.Irr q.1, (B.Y.group q.1).Tempered z →
    ∀ j : ((B.Y.group q.1).model z).representation.IntertwiningMap N.representation, j = 0

end MixedColumns

/-- Read the positive heads and their remainders from the two agreements,
using the group calculation of the second Jacquet derivative. -/
def MixedColumnsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {A : MixedTail.Scope T.spectrum} {b : W} {d : ℕ}
    (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep)
    {x y X Z : Key K} (E : Fiber T.L x) (F : MixedHead.Family B x y)
    (U : Fiber T.L X) (P : MixedHead.Family B X Z) (j : (B.packet x).Occ)
    (H : MixedColumns.Families Y σ E F U P j),
    2 ≤ d → Reads (T := T) A →
    (∀ (M : B.C.G) (v : TableIrr B), 2 ≤ d → 0 < H.rank → 0 < (B.index M).degree →
      (B.index M).SameFamily (B.index v.1) →
      (B.index v.1).degree = (B.index M).degree + 2 * d * H.rank →
      ∀ z, v = z ∨ (T.jac b d ^ 2) (atom v) z ≠ 0 → z.1 = M ∨ 2 < (B.index z.1).degree) →
    MixedColumns.Inductions Y σ (tableFiber B (B.P y).group (F.quotient j)) →
    Nonempty (MixedComponentEndpointRow.Data T A b d Y σ (tableFiber B (B.P y).group (F.quotient j)))

#check MixedColumnsStatement
end Langlands.Endoscopy.CoTempered
