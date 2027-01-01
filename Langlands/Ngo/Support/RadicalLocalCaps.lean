import Langlands.Ngo.Nonstandard.RadicalCoordinates

/-! # Specialization of the radical quotients of ordinary homology -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber)
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Support
open Geometry.Perverse Nonstandard Langlands.AlgebraicGeometry

attribute [local instance 30000] adicDerived

/-- Fixed transport on ordinary homology splits on the radical quotients
for every section at the special point. A comparison of intermediate caps
for one such section then gives the local Tate cap condition. -/
def RadicalLocalCapsStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (x y : X) (H : Db ℓ X),
    let T := (ordinary ℓ X (-1)).obj H
    ∀ (ω : CondensedQbarPairing ℓ X T), IsAlternatingCoefficientPairing ℓ X T ω →
    ∀ (V W : Type (u+1)) [AddCommGroup V] [Module (PadicAlgCl ℓ) V]
      [AddCommGroup W] [Module (PadicAlgCl ℓ) W]
      (q : (fiber ℓ X x).obj T →ₗ[PadicAlgCl ℓ] V)
      (r : (fiber ℓ X y).obj T →ₗ[PadicAlgCl ℓ] W),
      IsRadicalProjection ω x q → IsRadicalProjection ω y r →
    ∀ (Γ : Type u) [Group Γ] (φ : Γ →* ResidueGalois X y) (σ : fiber ℓ X x ⟶ fiber ℓ X y),
      IsFixedTransport φ σ →
      IsPolarizedResidueQuotient x q ∧ IsPolarizedResidueQuotient y r ∧
      HasFixedSplitTateImage q r (σ.app T).hom (fun g => residueRepresentation y T (φ g)) ∧
      ∀ (B : ℤ → Heart ℓ X) (m : ℤ)
        [∀ n, Module (ExteriorAlgebra (PadicAlgCl ℓ) V) (supportRow ℓ B x n)]
        [Module (ExteriorAlgebra (PadicAlgCl ℓ) W) (supportRow ℓ B y m)]
        (β : V →ₗ[PadicAlgCl ℓ] (fiber ℓ X x).obj T),
        q.comp β = LinearMap.id →
        HasIntermediateCaps ℓ B x y m ((rowResidueRepresentation y m B).comp φ)
          ((r.comp (σ.app T).hom).comp β) → HasLocalTateCaps.{u,u} B x y m q r

end Langlands.Ngo.Support
