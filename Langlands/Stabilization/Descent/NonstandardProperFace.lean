import Langlands.Stabilization.Descent.NonstandardFacePair
import Langlands.Stabilization.Descent.NonstandardCover

/-! # Comparing proper Levi terms on the specified faces at the ambient places -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Endoscopy.Nonstandard Endoscopy.Weighted MeasureTheory
open Langlands.Stabilization.Descent.Nonstandard.Bound
open scoped Classical Local

universe u

namespace Bound.LeviFace

variable {F : Type} [Field F] {A B C D : Pinned F}

/-- The Levi coefficient and the smaller triple refer to the same two faces. -/
structure RestrictedPair (X : LeviFace A C) (Y : LeviFace B D) (U : Triple C D) where
  action : FaceAction U
  pair : X.Pair Y action
  Ω : Type
  [finite : Fintype Ω]
  q : SimpleCorootMatching pair.M Ω
  N : (matchedCenter q).Clearing
  T : Triple A B
  restriction : X.Restriction Y U T

attribute [instance] RestrictedPair.finite

variable {X : LeviFace A C} {Y : LeviFace B D} {U : Triple C D}
  (Z : X.RestrictedPair Y U)

def RestrictedPair.coefficient : ℚ := Z.action.ρ.coefficient Z.pair.M

/-- The coefficient and distribution comparisons, with the maps out of the
actual derived covers and the ambient Galois actions on the two lattices. -/
def RestrictedPair.Compares [NumberField F] (M : Presentations.{u})
    (V : Finset (Place F)) (good : GoodPlaces Z.T V) : Prop :=
  let R := M.atTriple F A B Z.T V good
  R.D.Correspond R.C R.E ∧
  ∀ (L : LeviMeasure F C.datum Z.pair.M.first) (K : LeviMeasure F D.datum Z.pair.M.second),
    (∀ g, (L.s g).val = C.pin.galoisAction g) → (∀ g, (K.s g).val = D.pin.galoisAction g) →
    ∀ (j : L.E ≃L[ℝ] K.E), MeasurePreserving j L.μ K.μ →
    (∀ y, j (L.project y) = K.project (U.j.push y)) →
    K.modified / L.modified = (Z.coefficient : ℝ) ∧
    ∀ {E H : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup H] [Module ℂ H]
      (J : E →ₗ[ℂ] H) (x : E) (y : H)
      (i : NilTensor R.D.first →ₗ[ℂ] E) (k : NilTensor R.D.second →ₗ[ℂ] H),
      (∀ a, R.D.Identifies a → ∀ z, J (i z) = k (R.D.transport a z)) →
      (∀ z, R.C.Realizes R.D.first R.D.dg z → (↑(L.modified⁻¹) : ℂ) • x = i z) →
      (∀ z, R.E.Realizes R.D.second R.D.dh z → (↑(K.modified⁻¹) : ℂ) • y = k z) →
      Nonempty (Cover (matchedCenter Z.q) J x y) ∧ (Z.coefficient : ℂ) • J x = y

end Bound.LeviFace

/-- The numerical restrictions on the places descend to the two covers.
At a proper Levi of a one-orbit triple with different Cartan matrices,
apply strict induction and the two covering formulas at the very same level. -/
def NonstandardProperFaceStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (A B C D : Pinned F) (U : Triple C D)
    (X : LeviFace A C) (Y : LeviFace B D),
    threshold A ≤ threshold C ∧ threshold B ≤ threshold D ∧
    (∀ T : Triple A B, X.Restriction Y U T → ∀ V, GoodPlaces U V →
      (GoodPlaces T V ↔ ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V →
        Unramified A v ∧ Unramified B v)) ∧
    (X.Corresponding Y U ↔ Nonempty (X.RestrictedPair Y U)) ∧
    ∀ Z : X.RestrictedPair Y U, OneOrbit D → X.Proper → ¬SameCartan U →
      Z.q.L ≠ Set.univ ∧ Z.N.coefficient = Z.coefficient ∧ inductionBound Z.T < inductionBound U ∧
      ∀ (M : Presentations.{u}), M.Below (inductionBound U) →
        ∀ (V : Finset (Place F)), GoodPlaces U V →
          (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → Unramified A v ∧ Unramified B v) →
          ∃ good : GoodPlaces Z.T V, Z.Compares M V good

end Langlands.Stabilization.Descent.Nonstandard
