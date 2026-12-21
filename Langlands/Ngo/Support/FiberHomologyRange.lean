import Langlands.Ngo.Support.FiberHomology

/-! # Homology of a smooth fibre in nonpositive homological degrees -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj
open Langlands.Geometry.Perverse

universe u

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

/-- Apply the smooth trace to the class on the point and read the resulting
endomorphism of the zero shift of the unit as a scalar. -/
def fiberTrace (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d (toPoint X).left] :
    fiberHomology ℓ X d 0 →ₗ[PadicAlgCl ℓ] PadicAlgCl ℓ :=
  let τ := AlgebraicGeometry.ProEtale.CondensedRing.trace ℓ (toPoint X) d
  let z := (shiftFunctorZero (DerivedCategory (PointMod ℓ K)) ℤ).inv.app (𝟙_ _)
  (shiftedUnitEquiv ℓ K 0).symm.toLinearMap.comp (((gradedHom ℓ K 0).map (τ.hom ≫ z)).hom)

/-- For smooth fibres the compact homology complex has no positive cohomology.
For a connected smooth fibre with a rational point, trace identifies degree
zero with the coefficient field. -/
def FiberHomologyRangeStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)] (X : Over (Spec (.of K)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d (toPoint X).left],
    (∀ i : ℤ, i < 0 → Subsingleton (fiberHomology ℓ X d i)) ∧
    (ConnectedSpace X.left → ∀ _ : point K ⟶ X, Function.Bijective (fiberTrace ℓ X d))

end Langlands.Ngo.Support
