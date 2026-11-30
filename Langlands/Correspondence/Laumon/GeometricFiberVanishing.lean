import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.CondensedModelDescent
import WeilConjectures.CategoryTheory.Endofunctor.IsoAlgebraZero

/-!
# Vanishing under geometric pullback

Geometric pullback with the canonical Frobenius isomorphism detects the zero object
among pro-étale modules on a scheme over a finite field.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open scoped CategoryTheory.Obj ZeroObject

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- The geometric fibre with its canonical Frobenius structure detects zero modules. -/
theorem isZero_of_isZero_geometricFiberWeilLowerStar
    {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (hM : IsZero ((geometricFiberWeilLowerStar Λ f).obj M)) : IsZero M := by
  have h : IsZero ((upperStar Λ f.geometricFiberProj).obj M) :=
    Endofunctor.IsoAlgebra.carrier_isZero hM
  apply (IsZero.iff_id_eq_zero M).2
  exact (upperStar Λ f.geometricFiberProj).zero_of_map_zero (𝟙 M)
    (((upperStar Λ f.geometricFiberProj).map_id M).trans (h.eq_zero_of_src (𝟙 _)))


end AlgebraicGeometry.ProEtale.CondensedRing
