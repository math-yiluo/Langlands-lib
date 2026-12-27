import Langlands.Endoscopy.Classical.TitsUnitaryRange
import Langlands.Endoscopy.Classical.TitsEvenAction

/-! # Relative transport on the paired blocks of a simple datum -/

noncomputable section
set_option autoImplicit false
open Langlands.Endoscopy Langlands.Endoscopy.ClassicalTits
open Langlands.Endoscopy.EvenOrthogonal (Cuts StandardFlag)
open Langlands.Endoscopy.SplitBC (Family size)

namespace Langlands.Stabilization.Global
universe u v

namespace SimpleTransport

/-- Unsigned relative maps commuting with negative reversal on the full
linear diagonal, with ordered positive roots on each Levi. -/
def Twisted (b : Family) {n : ℕ} (c d : Cuts n) (x : Signed (size b n)) : Prop :=
  (Unitary.level b c).Relative (Unitary.level b d) x

/-- The common signed map of the general linear blocks. -/
def Match (b : Family) {n : ℕ} (c d : Cuts n) (x : Signed (size b n)) (y : Signed n) : Prop :=
  ∃ B : BlockMap c d, Unitary.Corresponds b B x ∧ BC.Corresponds B y

variable {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
  {m : ℕ} {δ : Fˣ}

/-- In type D an additional bit acts on the residual orthogonal factor.
The turns put the two flags into their block charts. -/
def MatchD (r : K) (s t : StandardFlag m δ) (x : Signed (size .sp (m+1))) (z : ZMod 2)
    (y : Signed (m+1)) : Prop :=
  ∃ B : BlockMap (Even.chartCuts s) (Even.chartCuts t), Unitary.Corresponds .sp B x ∧
    Even.Corresponds B z ((Even.turn t r).comp (y.comp (Even.turn s r)))

end SimpleTransport
open SimpleTransport

/-- The relative maps in paired type A and in the simple classical groups,
including both orthogonal components, correspond compatibly with composition. -/
def SimpleTransportStatement : Prop :=
  (∀ (b k : Family) (n : ℕ) (c d : Cuts n),
    (∀ x, Twisted b c d x → ∃! y, Match b c d x y) ∧
    (∀ y, (BC.level k c).Relative (BC.level k d) y → ∃! x, Match b c d x y) ∧
    (∀ x y, Match b c d x y → Twisted b c d x ∧ (BC.level k c).Relative (BC.level k d) y) ∧
    ∀ (e : Cuts n) x y x' y', Match b c d x y → Match b d e x' y' →
      Match b c e (x'.comp x) (y'.comp y)) ∧
  ∀ (F : Type u) [Field F] [NeZero (2 : F)] (K : Type v) [Field K] [NeZero (2 : K)]
    [Algebra F K] (m : ℕ) (δ : Fˣ) (r : K), r ^ 2 = algebraMap F K δ →
    ∀ s t : StandardFlag m δ,
    (∀ x, Twisted .sp (Even.chartCuts s) (Even.chartCuts t) x →
      ∀ z, (z ≠ 0 → (Even.chartCuts s).last < m+1) → ∃! y, MatchD r s t x z y) ∧
    (∀ y, (Even.level s r).Relative (Even.level t r) y →
      ∃! p : Signed (size .sp (m+1)) × ZMod 2, MatchD r s t p.1 p.2 y) ∧
    (∀ x z y, MatchD r s t x z y →
      Twisted .sp (Even.chartCuts s) (Even.chartCuts t) x ∧
      (z ≠ 0 → (Even.chartCuts s).last < m+1) ∧ (Even.level s r).Relative (Even.level t r) y ∧
      ∀ B : BlockMap (Even.chartCuts s) (Even.chartCuts t), Unitary.Corresponds .sp B x →
        (Even y.flips.card ↔ B.parity + z + Even.turnParity s r + Even.turnParity t r = 0)) ∧
    ∀ (q : StandardFlag m δ) x z y x' z' y', MatchD r s t x z y → MatchD r t q x' z' y' →
      MatchD r s q (x'.comp x) (z + z') (y'.comp y)

end Langlands.Stabilization.Global
