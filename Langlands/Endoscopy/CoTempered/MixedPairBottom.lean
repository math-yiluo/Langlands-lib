import Langlands.Endoscopy.CoTempered.MixedColumns
import Langlands.Endoscopy.CoTempered.MixedTwoChoices
import Langlands.Endoscopy.CoTempered.MixedComponentSelectionTable

/-! # The two standard characters at the equal-length mark -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter ECR Packet MixedEndpoint MixedTable Multiset
open MixedTableScope MixedReplacement
open scoped Classical
universe t v k i g r o w f s u
set_option maxHeartbeats 6000000
namespace MixedPairBottom
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {T : JacquetTable B W} {A : MixedTail.Scope T.spectrum} {b : W} {d : ℕ}
    (Y : InitialBounded.Segment A.spectrum b d)
    {x y X Z : Key K} (E : Fiber T.L x) (F : MixedHead.Family B x y)
    (U : Fiber T.L X) (P : MixedHead.Family B X Z)

/-- The local induction comparisons on the two tempered fibers. Reciprocity
is required only on the upper packet at a member of the indicated induction. -/
structure Comparisons where
  infinitesimal : TableIrr B → Multiset (W × ℤ × ℕ)
  read : ∀ ξ : TableOcc B, infinitesimal ξ.code = initialStrings (ξ.param T.L)
  lengths : ∀ (ξ : TableOcc B) c n, (c,n) ∈ ξ.param T.L → 0 < n
  weights : ∀ (l : (B.packet X).Occ) (π : B.S.Irr (B.P Z).group),
    (P.standard l).factors π.val ≠ 0 → infinitesimal (tableFiber B (B.P Z).group π) =
      initialStrings ((U.occ l).param T.L) + initialStrings {(b,d)} + initialStrings {(b,d-2)}
  covered : ∀ (l : (B.packet X).Occ) (π : B.S.Irr (B.P Z).group),
    (P.standard l).factors π.val ≠ 0 → (B.group Z).Tempered π →
      ∃ ξ : TableOcc B, ξ.code = tableFiber B (B.P Z).group π
  opposite : ∀ j, Y.R (atom (E.occ j).code) = Y.L (atom (E.occ j).code)
  exchange : ∀ j, Y.L (Y.A (atom (E.occ j).code)) = Y.A (Y.L (atom (E.occ j).code))
  unitary : ∀ u : TableIrr B, temp u → Pure temp (Y.A (atom u))
  inner : ∀ j, MixedEndpointRow.Quotient (B := B)
    (Y.B (atom (tableFiber B (B.P y).group (F.quotient j))))
  N : (B.packet x).Occ → SmoothRep.{0,g,r} ℂ (B.group y).X
  reciprocity : ∀ j l, Y.A (atom (E.occ j).code) (U.occ l).code ≠ 0 → ∀ a,
    T.jac b d (atom (U.occ l).code) = atom a → ∃ z, a = tableFiber B (B.P y).group z ∧
      ∃ m : ((B.group y).model z).representation.IntertwiningMap (N j).representation, m ≠ 0
  negative : ∀ j (z : B.S.Irr (B.P y).group), (B.group y).Tempered z →
    ∀ m : ((B.group y).model z).representation.IntertwiningMap (N j).representation, m = 0
end MixedPairBottom

/-- The case where the chain ends at the first length and the mark is the
same block. The additional occurrences are the two positions of one GL block. -/
def MixedPairBottomStatement : Prop :=
  MixedReplacementStatement.{w} → MixedTwoChoicesStatement.{t,v,k,i,g,r,o,w} →
  MixedColumnsStatement.{t,v,k,i,g,r,o,w} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    {E : Type f} [Field E] [TopologicalSpace E] (T : JacquetTable B W)
    (D : TableJacquetData B E W) (A : MixedTail.Scope T.spectrum) (G : Index (Quadratic V)),
    MixedComponentSelectionTable.System.{g,r,i,o,w,t,v,k,f,s} T D A G →
    (∀ τ : TableOcc B, JacquetBlocks.dim D.rank (τ.param T.L) = τ.key.G.degree) →
    ∀ (X : StarCaseData.{u,g,r,i,o,w} W) (C : StarChain X.φ₀ X.p₀),
    C.CaseC → C.t = C.d → X.block = C.ρ → X.D.b = C.d → (∀ z ∈ X.φ₀, 0 < z.2) →
    0 < D.rank C.ρ → ∀ (Y : InitialBounded.Segment A.spectrum C.ρ C.d)
    {x y z : Key K} (h : B.Presentation z) (b₀ : Fiber T.L h.residual)
    (F : MixedHead.Family B h.residual x) (U : Fiber T.L z) (P : MixedHead.Family B z y)
    (b : {j // B.C.goodType (B.P z).group (h.gl j)}), h.t = 1 →
    (∀ j, T.L.label z (h.keep j) = T.L.label h.residual j) →
    (∀ v, T.L.label z (h.places (.inr (b,v))) = (X.block,X.D.b)) →
    Finset.univ.val.map (T.L.label h.residual) =
      natBlocks (MixedShift.replacement X C id rfl rfl).blocks.base →
    Within G z.G → B.PairingBijection z →
    (∀ j k, (B.P z).block j = (B.P z).block k → T.L.label z j = T.L.label z k) →
    x.G.SameFamily y.G → x.G.degree = h.residual.G.degree + 2 * ((C.d-1) * D.rank C.ρ) →
    y.G.degree = z.G.degree + 2 * ((C.d-1) * D.rank C.ρ) →
    Agrees (T := T) b₀ F Y.L → Agrees (T := T) U P Y.L →
    (∀ (M : B.C.G) (v : TableIrr B), 2 ≤ C.d → 0 < D.rank C.ρ → 0 < (B.index M).degree →
      (B.index M).SameFamily (B.index v.1) →
      (B.index v.1).degree = (B.index M).degree + 2 * C.d * D.rank C.ρ →
      ∀ a, v = a ∨ (T.jac C.ρ C.d ^ 2) (atom v) a ≠ 0 → a.1 = M ∨ 2 < (B.index a.1).degree) →
    MixedPairBottom.Comparisons Y b₀ F U P →
    ∀ j (hj : A.mem (b₀.occ j)), Nonempty (MixedComponentEndpointRow.Data T A C.ρ C.d Y
      ⟨b₀.occ j,hj⟩ (tableFiber B (B.P x).group (F.quotient j)))

#check MixedPairBottomStatement
end Langlands.Endoscopy.CoTempered
