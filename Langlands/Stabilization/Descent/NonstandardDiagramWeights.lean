import Langlands.Stabilization.Descent.NonstandardDiagramProduct

/-! # Directed edge weights for nonstandard diagrams -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard
open scoped Classical

namespace Bound

variable {F : Type} [Field F] {A B : Pinned F}

def Adjacent (i j : Vertex B) : Prop := i ≠ j ∧ linked i j

/-- The contribution of one neighbor to the simple coroot pairing
with the sum of the positive roots, normalized by the diagonal coefficient. -/
noncomputable def weight (h : Vertex B → ℕ) (i j : Vertex B) : ℚ :=
  if i = j then 0 else -(B.datum.datum.pairing j.val i.val : ℚ) * h j / h i

/-- Row bounds and the restriction on a strictly increasing scale. -/
structure DiagramWeights (T : Triple A B) (w : Vertex B → Vertex B → ℚ) : Prop where
  nonneg : ∀ i j, 0 ≤ w i j
  total : ∀ i, ∑ j, w i j < 2
  edge : ∀ i j, Adjacent i j → 1 ≤ w i j * w j i
  jump : ∀ i j, Adjacent i j → T.b i.val < T.b j.val →
    (w i j * w j i = 2 ∧ T.b j.val = 2 * T.b i.val) ∨
    (w i j * w j i = 3 ∧ T.b j.val = 3 * T.b i.val)

end Bound

open Langlands.Stabilization.Descent.Nonstandard.Bound

/-- Cartan restrictions used to detect the scale profiles of III.6.1. -/
def NonstandardDiagramWeightsStatement : Prop :=
  ∀ (F : Type) [Field F] (A B : Pinned F) (T : Triple A B),
    (∀ i j, T.b i * (A.datum.datum.pairing (T.τ i) (T.τ j) : ℚ) =
      T.b j * (B.datum.datum.pairing i j : ℚ)) ∧
    ∃ h : Vertex B → ℕ, (∀ i, 0 < h i) ∧
      (∀ i : Vertex B, ∑ j : Vertex B,
        (h j : ℤ) * B.datum.datum.pairing j.val i.val = 2) ∧
      DiagramWeights T (weight h)

end Langlands.Stabilization.Descent.Nonstandard
