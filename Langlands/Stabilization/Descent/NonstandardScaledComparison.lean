import Langlands.Stabilization.Descent.NonstandardScaledMatching
import Langlands.Stabilization.Descent.NonstandardComparison

/-! # Change of scalar in the global test criterion of VI.5.6 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Langlands.Stabilization.Geometric Local Endoscopy.Nonstandard Endoscopy.Weighted
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {B : Pinned F} {Q : Pins V} {W : Ordinary.{u} B V}

/-- Evaluation of the unipotent coefficient is unchanged on pulling back a
Lie product test by inverse homothety, in the sense of exponential germs. -/
def Chart.ScaleInvariant (E : Chart W Q) (dh : Measures Q) (q : ℚ) : Prop :=
  ∀ (g : TestFamily Q) φ ψ, E.Extends g φ →
    ExpGerm Q (E.realize ψ)
      (fun X => productTest Q g (fun v => (q : AtPlace F v.val)⁻¹ • X v)) →
    E.value dh φ = E.value dh ψ

/-- The product formula cancels the local multipliers. This reduces the
comparison for the scaled triples to one coefficient on the second group. -/
def NonstandardScaledComparisonStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ), q ≠ 0 →
    (∀ w : InfinitePlace F, (Sum.inl w : Place F) ∈ V) →
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    ∀ k d : ℕ, (∏ v : V, rowFactor v.val (q : AtPlace F v.val) k d) = 1 ∧
    ∀ (P Q : Pins V) (D D' : Comparison P Q), D'.dg = D.dg → D'.dh = D.dh →
      (∀ v, Scaled (D.triple v) (D'.triple v) q) →
      (∀ v, RegularDimensions (Q v) k d) →
      ∃ (i : TestFamily P ≃ TestFamily P) (j : TestFamily Q ≃ TestFamily Q),
        (∀ f, productTest P (i f) = productTest P f) ∧
        (∀ g X, productTest Q (j g) X =
          productTest Q g (fun v => (q : AtPlace F v.val)⁻¹ • X v)) ∧
        (∀ f g, D.matching f g ↔ D'.matching (i f) (j g)) ∧
        ∀ (A B : Pinned F) (U : Ordinary.{u} A V) (W : Ordinary.{u} B V)
          (C : Chart U P) (E : Chart W Q),
          (E.GermConditions → E.ScaleInvariant D.dh q →
            (D.EqualOnMatches C E ↔ D'.EqualOnMatches C E)) ∧
          (C.GermConditions → (∀ v, BothWays (D.triple v) (D.dg v) (D.dh v)) →
            D.EqualOnMatches C E → D'.EqualOnMatches C E → E.ScaleInvariant D.dh q)

end Langlands.Stabilization.Descent.Nonstandard
