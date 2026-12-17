import Langlands.Endoscopy.Nonstandard.PairedRootData

/-! # The fixed torus and the quotient torus of a twisted diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard
open scoped TensorProduct

universe u
variable {D D' : BasedDatum.{0,0,0}}

/-- Left action on cocharacters, inverse to the contravariant coweight map. -/
def diagramTwist (θ : D.datum.Aut) : D.Y ≃ₗ[ℤ] D.Y :=
  θ.coweightEquiv.symm

/-- `π` is the composite on cocharacters of `T → T/θ` and the diagram
identification with the first endoscopic torus. The kernel is saturated. -/
structure DiagramTorusQuotient (D D' : BasedDatum.{0,0,0}) (θ : D.datum.Aut)
    (n : ℕ) (π : D.Y →+ D'.Y) : Prop where
  positive : 0 < n
  period : (diagramTwist (D := D) θ) ^ n = 1
  onto : Function.Surjective π
  kernel : ∀ x, π x = 0 ↔ ∃ m : ℕ, 0 < m ∧
    ∃ y : D.Y, m • x = y - diagramTwist (D := D) θ y

/-- Norm numerator for the inverse of the fixed-to-quotient map. -/
def diagramNorm (θ : D.datum.Aut) (n : ℕ) (x : D.Y) : D.Y :=
  ∑ i ∈ Finset.range n, (diagramTwist (D := D) θ ^ i) x

/-- The inverse direction of §5.3 on the full ambient torus. -/
def IsDiagramInverse (k : Type u) [CommRing k] (θ : D.datum.Aut)
    (π : D.Y →+ D'.Y) (j : k ⊗[ℤ] D'.Y →ₗ[k] k ⊗[ℤ] D.Y) : Prop :=
  (∀ y, (diagramTwist (D := D) θ).toLinearMap.baseChange k (j y) = j y) ∧
  (∀ y, π.toIntLinearMap.baseChange k (j y) = y)

/-- The map from the connected fixed torus to the quotient is an
isogeny with kernel killed by `n`. After inverting `n`, its inverse
is computed by averaging a lift. -/
def DiagramTorusStatement : Prop :=
  ∀ {D D' : BasedDatum.{0,0,0}} (θ : D.datum.Aut) (n : ℕ) (π : D.Y →+ D'.Y),
    DiagramTorusQuotient D D' θ n π →
    Set.InjOn π {x | diagramTwist (D := D) θ x = x} ∧
    (∀ y : D'.Y, ∃ x : D.Y, diagramTwist (D := D) θ x = x ∧ π x = n • y) ∧
    ∀ (k : Type u) [CommRing k], IsUnit (n : k) →
      (∃! j, IsDiagramInverse (D := D) (D' := D') k θ π j) ∧
      ∀ j, IsDiagramInverse (D := D) (D' := D') k θ π j →
        (∀ x : D.Y, (n : k) • j ((1 : k) ⊗ₜ[ℤ] π x) =
          (1 : k) ⊗ₜ[ℤ] diagramNorm (D := D) θ n x) ∧
        ∀ x, (diagramTwist (D := D) θ).toLinearMap.baseChange k x = x →
          j (π.toIntLinearMap.baseChange k x) = x

end Langlands.Endoscopy.Weighted
