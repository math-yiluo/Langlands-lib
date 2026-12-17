import Langlands.Ngo.Local.CameralNaturality
import Langlands.GroupScheme.Loop.NeutralCosets

/-! # Semilinear action on the generic cameral group and on loops -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard Langlands.Endoscopy.ConnectedCentreDatum
open CommutativeAlgebra.NormalizedCover Multiplicative

universe u v r t

/-- Construct the arithmetic maps of generic points and loops from a field
map and a map of the character lattice compatible with inertia. -/
def CameralLoopActionStatement : Prop :=
  ∀ {K : Type v} {L : Type r} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    [IsGalois (LaurentSeries K) L]
    (D : BasedDatum.{u,v,v}) {I : Type t} [Group I]
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* D.datum.weylGroup)
    {C : Type v} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    (ρ : D.datum.weylGroup →* (C →ₐ[PowerSeries K] C))
    (y : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L),
    Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C) = Nat.card D.datum.weylGroup →
    Function.Injective (fun w => y.comp (genericAction (LaurentSeries K) ρ w)) →
    Function.Surjective θ → (∀ i a, θ i (y a) = y (genericAction (LaurentSeries K) ρ (π i) a)) →
    ∀ (φ : L →+* L) (b : D.X →ₗ[ℤ] D.X),
    (∀ i', ∃ i, (∀ z, φ (θ i z) = θ i' (φ z)) ∧
      ∀ x, b (characterRep D π i' x) = characterRep D π i (b x)) →
    let Pts := FixedWeil.points ρ (characterAction D.datum)
      (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))
    let ev := weilGenericEval ρ (characterAction D.datum) y
    let σ := fun p : Pts =>
      (Units.map φ.toMonoidHom).comp ((ev p).comp b.toAddMonoidHom.toMultiplicative)
    ∃ S : Pts →* Pts, (∀ p, ev (S p) = σ p) ∧
      (∀ S' : Pts → Pts, (∀ p, ev (S' p) = σ p) → S' = S) ∧
      (Function.Bijective φ → Function.Bijective b → Function.Bijective S) ∧
      ∀ (J G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
        (i : J ⟶ G),
      let A := CommAlgCat.of (CommRingCat.of K) K
      ∀ (l : (loop G).obj A →* Pts), Function.Bijective l → Function.Bijective (targetLoop i) →
      let w₀ := l.comp (targetLoop i)
      ∃ R : (loop J).obj A →* (loop J).obj A, (∀ x, w₀ (R x) = S (w₀ x)) ∧
        (∀ R' : (loop J).obj A → (loop J).obj A, (∀ x, ev (w₀ (R' x)) = σ (w₀ x)) → R' = R) ∧
        (Function.Bijective S → Function.Bijective R)

end Langlands.Ngo.Local
