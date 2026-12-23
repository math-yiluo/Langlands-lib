import Langlands.Endoscopy.CoTempered.MixedEndpointRow
import Langlands.Endoscopy.CoTempered.MixedTable
import Langlands.Endoscopy.CoTempered.MixedTailFamily
import Langlands.Endoscopy.CoTempered.InitialBounded
import Langlands.Endoscopy.CoTempered.JacquetLimits
import Langlands.Endoscopy.CoTempered.TableDerivative

/-! # The split endpoint with a placement condition -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset
open scoped Classical
universe t v k i g r o w
namespace MixedComponentEndpointRow
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) (A : MixedTail.Scope T.spectrum) (b : W) (d : ℕ)
    (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep) (q : TableIrr B)

/-- Local comparisons at the stripped tempered member `σ`. The full pair
splits. Positive and negative segment induction agree on its class. -/
structure Data where
  bound : Y.weight (σ.val.param T.L + replicate 2 (b,d)) ≤ Y.cap
  split : ∃ u v : TableIrr B, u ≠ v ∧ Y.A (atom σ.val.code) u ≠ 0 ∧ Y.A (atom σ.val.code) v ≠ 0
  opposite : Y.R (atom σ.val.code) = Y.L (atom σ.val.code)
  exchange : Y.L (Y.A (atom σ.val.code)) = Y.A (Y.L (atom σ.val.code))
  base : ∃ D : TableIrr B →₀ ℕ, Y.L (atom σ.val.code) = atom q + D ∧ Pure temp D
  unitary : ∀ u : TableIrr B, temp u → Pure temp (Y.A (atom u))
  inner : MixedEndpointRow.Quotient (B := B) (Y.B (atom q))
  N : SmoothRep.{0,g,r} ℂ (B.Y.group q.1).X
  reciprocity : ∀ u : TableIrr B, Y.A (atom σ.val.code) u ≠ 0 → ∀ y, T.jac b d (atom u) = atom y →
    ∃ z, y = tableFiber B q.1 z ∧
      ∃ j : ((B.Y.group q.1).model z).representation.IntertwiningMap N.representation, j ≠ 0
  negative : ∀ z : B.S.Irr q.1, (B.Y.group q.1).Tempered z →
    ∀ j : ((B.Y.group q.1).model z).representation.IntertwiningMap N.representation, j = 0
  head : TableIrr B → TableIrr B
  injective : ∀ u v : TableIrr B, Y.A (atom σ.val.code) u ≠ 0 → Y.A (atom σ.val.code) v ≠ 0 →
    head u = head v → u = v
  placement : ∀ u, Y.A (atom σ.val.code) u ≠ 0 → ∀ y, Y.L (atom u) y ≠ 0 →
    ∀ z, y = z ∨ (T.jac b d ^ 2) (atom y) z ≠ 0 → z.1 = q.1 ∨ 2 < (B.index z.1).degree
  standard : ∀ u : TableIrr B, Y.A (atom σ.val.code) u ≠ 0 → ¬ temp (head u) ∧
    ∃ D : TableIrr B →₀ ℕ, Y.L (atom u) = atom (head u) + D ∧ Pure (fun y => ∃ ξ : TableOcc B,
      ξ.code = y ∧ ξ.param T.L = σ.val.param T.L + replicate 3 (b,d) + JacquetBlocks.added b d 1) D

end MixedComponentEndpointRow

/-- Identify a constituent of the split pair with vanishing full derivative,
and obtain the endpoint comparison for the residual standard quotient. -/
def MixedComponentEndpointRowStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) (A : MixedTail.Scope T.spectrum) (b : W) (d : ℕ)
    (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep) (q : TableIrr B),
    2 ≤ d → (b,d) ∉ σ.val.param T.L → (d = 2 ∨ (b,d-2) ∈ σ.val.param T.L) →
    JacquetOccurrence.Outside T b σ.val → T.system.Criterion → T.Previous →
    (∀ ξ : TableOcc B, ξ.code.1 = q.1 ∨ 2 < (B.index ξ.code.1).degree → temp ξ.code) → (∀ ψ, SeparatesAt A.spectrum.system ψ) →
    MixedComponentEndpointRow.Data T A b d Y σ q →
    ∃ v : A.spectrum.Rep, T.system.deriv b d v.val = none ∧
      Nonempty (Row (T.jac b d) Y.A Y.L Y.R Y.B temp σ.val.code q v.val.code)

#check MixedComponentEndpointRowStatement
end Langlands.Endoscopy.CoTempered
