import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Codimension for moving points on a curve and blocks of affine coordinates -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order
open scoped ENat

universe u v

namespace Langlands.AlgebraicGeometry

/-- A tuple of `n` distinct geometric points on a relative smooth curve descends to
an algebraically closed field over which scalar extension adds at most `n` to
pointwise codimension on a locally noetherian parameter scheme. -/
def ConfigurationFieldStatement : Prop :=
  ∀ (B X A : Scheme.{u}) (f : X ⟶ B) [SmoothOfRelativeDimension 1 f]
    (a : A ⟶ B) [IsLocallyNoetherian A] (Ω : Type u) [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ B) (n : ℕ) (x : Fin n → (Spec (.of Ω) ⟶ X)),
    Function.Injective x → (∀ i, x i ≫ f = s) →
    ∃ (K : Type u) (_ : Field K) (_ : IsAlgClosed K) (φ : K →+* Ω)
      (t : Spec (.of K) ⟶ B) (y : Fin n → (Spec (.of K) ⟶ X)),
      Spec.map (CommRingCat.ofHom φ) ≫ t = s ∧
      Function.Injective y ∧ (∀ i, y i ≫ f = t) ∧
      (∀ i, Spec.map (CommRingCat.ofHom φ) ≫ y i = x i) ∧
      ∀ z : (pullback a t : Scheme),
        coheight z ≤ coheight (pullback.fst a t z) + (n : ℕ∞)

/-- Projection of an affine space onto the coordinates in one block. -/
noncomputable def blockProjection (K : Type u) [Field K] (J : Type v) {n : ℕ} (i : Fin n) :
    Spec (.of (MvPolynomial (Fin n × J) K)) ⟶ Spec (.of (MvPolynomial J K)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename (R := K) (Prod.mk i : J → Fin n × J)).toRingHom)

/-- Lower bound by all block codimensions at an arbitrary point of the joint affine space. -/
def BlockCoheightStatement : Prop :=
  ∀ (K : Type (max u v)) [Field K] (J : Type v) (n : ℕ)
    (z : Spec (.of (MvPolynomial (Fin n × J) K))),
    ∑ i : Fin n, coheight (blockProjection K J i z) ≤ coheight z

/-- At `n` distinct marked points, flat joint evaluation gives a codimension bound on
the parameter. The local tests take place over fields of definition of the tuple.
They can be applied to an extension-valued parameter. -/
def MovingPointIncidenceStatement : Prop :=
  ∀ (B X A : Scheme.{max u v}) (f : X ⟶ B) [SmoothOfRelativeDimension 1 f]
    (a : A ⟶ B) [IsLocallyNoetherian A]
    (Ω : Type (max u v)) [Field Ω] [IsAlgClosed Ω]
    (b : Spec (.of Ω) ⟶ A) (n : ℕ) (x : Fin n → (Spec (.of Ω) ⟶ X))
    (d : Fin n → ℕ), Function.Injective x → (∀ i, x i ≫ f = b ≫ a) →
    (∀ (K : Type (max u v)) [Field K] [IsAlgClosed K] (φ : K →+* Ω)
      (t : Spec (.of K) ⟶ B) (y : Fin n → (Spec (.of K) ⟶ X))
      (hb : b ≫ a = Spec.map (CommRingCat.ofHom φ) ≫ t),
      Function.Injective y → (∀ i, y i ≫ f = t) →
      (∀ i, Spec.map (CommRingCat.ofHom φ) ≫ y i = x i) →
      ∃ (J : Type v) (e : pullback a t ⟶ Spec (.of (MvPolynomial (Fin n × J) K))),
        Flat e ∧ ∀ i : Fin n,
          let z := pullback.lift b (Spec.map (CommRingCat.ofHom φ)) hb (IsLocalRing.closedPoint Ω)
          (d i : ℕ∞) + 1 ≤ coheight (blockProjection K J i (e z))) →
    ((∑ i, d i : ℕ) : ℕ∞) ≤ coheight (b (IsLocalRing.closedPoint Ω))

end Langlands.AlgebraicGeometry
