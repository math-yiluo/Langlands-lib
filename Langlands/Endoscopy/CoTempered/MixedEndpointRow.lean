import Langlands.Endoscopy.CoTempered.MixedTable
import Langlands.Endoscopy.CoTempered.MixedTailFamily
import Langlands.Endoscopy.CoTempered.InitialBounded
import Langlands.Endoscopy.CoTempered.JacquetLimits
import Langlands.Endoscopy.CoTempered.TableDerivative

/-! # The split bottom induction at the coincident endpoint -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification ECR Packet MixedEndpoint MixedTable Multiset
open scoped Classical
universe t v k i g r o w
namespace MixedEndpointRow
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) (A : MixedTail.Scope T.spectrum) (b : W) (d : ℕ)
    (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep) (q : TableIrr B)

/-- A decomposition into summands realized as a quotient of standard modules
with distinct positive heads. -/
structure Quotient (v : TableIrr B →₀ ℕ) where
  G : B.C.G
  n : ℕ
  m : ℕ
  S : Fin n → StandardModule.{g,r} (B.Y.group G).X
  z : Fin m → B.S.Irr G
  support : ∀ u, v u ≠ 0 → ∃ j, u = tableFiber B G (z j)
  positive : ∀ j (y : B.S.Irr G), y.val = (S j).label → ¬ (B.Y.group G).Tempered y
  distinct : Function.Injective (fun j => (S j).label)
  onto : SemisimpleQuotient S (fun j => (z j).val)

/-- Local comparisons at the stripped tempered member `σ`. The full pair
splits. Positive and negative segment induction agree on its class. -/
structure Data where
  bound : Y.weight (σ.val.param T.L + replicate 2 (b,d)) ≤ Y.cap
  split : ∃ u v : TableIrr B, u ≠ v ∧ Y.A (atom σ.val.code) u ≠ 0 ∧ Y.A (atom σ.val.code) v ≠ 0
  opposite : Y.R (atom σ.val.code) = Y.L (atom σ.val.code)
  exchange : Y.L (Y.A (atom σ.val.code)) = Y.A (Y.L (atom σ.val.code))
  base : ∃ D : TableIrr B →₀ ℕ, Y.L (atom σ.val.code) = atom q + D ∧ Pure temp D
  unitary : ∀ u : TableIrr B, temp u → Pure temp (Y.A (atom u))
  inner : Quotient (B := B) (Y.B (atom q))
  N : SmoothRep.{0,g,r} ℂ (B.Y.group q.1).X
  reciprocity : ∀ u : TableIrr B, Y.A (atom σ.val.code) u ≠ 0 → ∀ y, T.jac b d (atom u) = atom y →
    ∃ z, y = tableFiber B q.1 z ∧
      ∃ j : ((B.Y.group q.1).model z).representation.IntertwiningMap N.representation, j ≠ 0
  negative : ∀ z : B.S.Irr q.1, (B.Y.group q.1).Tempered z →
    ∀ j : ((B.Y.group q.1).model z).representation.IntertwiningMap N.representation, j = 0
  head : TableIrr B → TableIrr B
  injective : ∀ u v : TableIrr B, Y.A (atom σ.val.code) u ≠ 0 → Y.A (atom σ.val.code) v ≠ 0 →
    head u = head v → u = v
  standard : ∀ u : TableIrr B, Y.A (atom σ.val.code) u ≠ 0 → ¬ temp (head u) ∧
    ∃ D : TableIrr B →₀ ℕ, Y.L (atom u) = atom (head u) + D ∧ Pure (fun y => ∃ ξ : TableOcc B,
      ξ.code = y ∧ ξ.param T.L = σ.val.param T.L + replicate 3 (b,d) + JacquetBlocks.added b d 1) D

end MixedEndpointRow

/-- Identify a constituent of the split pair with vanishing full derivative,
and obtain the endpoint comparison for the residual standard quotient. -/
def MixedEndpointRowStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w} [DecidableEq W]
    (T : JacquetTable B W) (A : MixedTail.Scope T.spectrum) (b : W) (d : ℕ)
    (Y : InitialBounded.Segment A.spectrum b d) (σ : A.spectrum.Rep) (q : TableIrr B),
    2 ≤ d → (b,d) ∉ σ.val.param T.L → (d = 2 ∨ (b,d-2) ∈ σ.val.param T.L) →
    JacquetOccurrence.Outside T b σ.val → T.system.Criterion → T.Previous →
    (∀ ξ : TableOcc B, temp ξ.code) → (∀ ψ, SeparatesAt A.spectrum.system ψ) →
    MixedEndpointRow.Data T A b d Y σ q →
    ∃ v : A.spectrum.Rep, T.system.deriv b d v.val = none ∧
      Nonempty (Row (T.jac b d) Y.A Y.L Y.R Y.B temp σ.val.code q v.val.code)

#check MixedEndpointRowStatement
end Langlands.Endoscopy.CoTempered
