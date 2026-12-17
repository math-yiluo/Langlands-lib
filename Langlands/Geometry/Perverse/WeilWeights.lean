import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.ComplexWeights
import WeilConjectures.WeilSheaf.VerdierDual

/-! # Upper and dual lower weight bounds on Weil complexes -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Verdier dual of a Weil complex, using the exceptional adjunction
available over a separated base. -/
def weilDual {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] (K : WeilComplex k ℓ X) : WeilComplex k ℓ X :=
  letI := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  (WeilComplex.verdierDual k ℓ X).obj (op K)

/-- Lower weight bound defined by the upper weight bound on the dual. -/
def WeilWeightGE {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ)
    (K : WeilComplex k ℓ X) : Prop :=
  (weilDual K).IsMixedOfWeightsAtMost ι (-w)

/-- Purity relative to `ι` includes both bounds with the cohomological shifts. -/
def WeilPure {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime]
    [Fact (ringChar k ≠ ℓ)] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ)
    (K : WeilComplex k ℓ X) : Prop :=
  K.IsMixedOfWeightsAtMost ι w ∧ WeilWeightGE ι w K

/-- Duality negates weights, shifts translate them, and proper direct image
preserves purity for Weil complexes. -/
def WeilWeightsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (w : ℝ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] (K : WeilComplex k ℓ X),
    (WeilPure ι (-w) (weilDual K) ↔ WeilPure ι w K) ∧
    (∀ n : ℤ, WeilPure ι (w + n) (K⟦n⟧) ↔ WeilPure ι w K) ∧
    ∀ (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
      [QuasiCompact (Y ↘ Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
      (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [IsProper f],
      WeilPure ι w K → WeilPure ι w ((WeilComplex.derivedLowerShriek k ℓ f).obj K) ∧
        WeilPure ι w ((WeilComplex.derivedLowerStar f).obj K)

end Langlands.Geometry.Perverse
