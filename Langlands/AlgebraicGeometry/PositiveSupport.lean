import Langlands.AlgebraicGeometry.ConfigurationField
import Langlands.AlgebraicGeometry.SchemeCodimension
import Mathlib.Combinatorics.Enumerative.Composition

/-! # Positive support and codimension for a fixed total weight -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open scoped ENat

universe u v

namespace Langlands.AlgebraicGeometry

/-- Weights at geometric points of `X` above a geometric parameter of `A`. -/
abbrev GeometricWeight {B : Scheme.{u}} (X A : Over B) :=
  ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ A.left),
    (Over.mk (b ≫ A.hom) ⟶ X) → ℕ

/-- Scheme points with a geometric lift having finite positive support and total weight `d`. -/
def totalWeightLocus {B : Scheme.{u}} {X A : Over B} (w : GeometricWeight X A) (d : ℕ) :
    Set A.left :=
  {p | ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (b : Spec (.of Ω) ⟶ A.left),
    b (IsLocalRing.closedPoint Ω) = p ∧
    ∃ s : Finset (Over.mk (b ≫ A.hom) ⟶ X),
      (∀ x, x ∈ s ↔ 0 < w Ω b x) ∧ ∑ x ∈ s, w Ω b x = d}

/-- Image in `A` of the incidence condition for an ordered list of positive weights.
The tuple enumerates the whole positive support without repetitions. -/
def partitionLocus {B : Scheme.{u}} {X A : Over B} (w : GeometricWeight X A)
    {d : ℕ} (c : Composition d) : Set A.left :=
  {p | ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (b : Spec (.of Ω) ⟶ A.left),
    b (IsLocalRing.closedPoint Ω) = p ∧
    ∃ x : Fin c.length → (Over.mk (b ≫ A.hom) ⟶ X),
      Function.Injective x ∧ (∀ i, w Ω b (x i) = c.blocksFun i) ∧
      (∀ y, 0 < w Ω b y → y ∈ Set.range x)}

/-- A fixed total gives finitely many ordered partitions. Flat evaluation on tuples of at
most `d` distinct points, with one extra unit of codimension per positive weight, bounds
the codimensions of all the projected loci and of their union. -/
def PositiveSupportStatement : Prop :=
  ∀ (B : Scheme.{max u v}) (X A : Over B) [SmoothOfRelativeDimension 1 X.hom]
    [IsLocallyNoetherian A.left] (w : GeometricWeight X A) (d : ℕ),
    totalWeightLocus w d = ⋃ c : Composition d, partitionLocus w c ∧
    ((∀ (Ω : Type (max u v)) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ A.left)
      (n : ℕ) (x : Fin n → (Over.mk (b ≫ A.hom) ⟶ X)),
      0 < n → n ≤ d → Function.Injective x → (∀ i, 0 < w Ω b (x i) ∧ w Ω b (x i) ≤ d) →
      ∀ (K : Type (max u v)) [Field K] [IsAlgClosed K] (φ : K →+* Ω)
        (t : Spec (.of K) ⟶ B) (y : Fin n → (Spec (.of K) ⟶ X.left))
        (hb : b ≫ A.hom = Spec.map (CommRingCat.ofHom φ) ≫ t),
        Function.Injective y → (∀ i, y i ≫ X.hom = t) →
        (∀ i, Spec.map (CommRingCat.ofHom φ) ≫ y i = (x i).left) →
        ∃ (J : Type v) (e : pullback A.hom t ⟶ Spec (.of (MvPolynomial (Fin n × J) K))),
          Flat e ∧ ∀ i : Fin n,
            let z := pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb (IsLocalRing.closedPoint Ω)
            (w Ω b (x i) : ℕ∞) + 1 ≤ coheight (blockProjection K J i (e z))) →
      (∀ c : Composition d, (d : ℕ∞) ≤ schemeCodim (partitionLocus w c)) ∧
      (d : ℕ∞) ≤ schemeCodim (totalWeightLocus w d))

end Langlands.AlgebraicGeometry
