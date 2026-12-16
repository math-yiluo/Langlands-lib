import Langlands.Cohomology.Profinite.Dimension.Procyclic
import WeilConjectures.Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KrullTopology
import Mathlib.GroupTheory.Torsion

/-!
# Evaluating continuous first cohomology at geometric Frobenius

The choice of generator fixes the sign of the identification with torsion
coinvariants. Here it is the inverse of the cardinality power map.
-/

namespace Langlands.ProfiniteCohomology

universe u

/-- Geometric Frobenius generates the absolute Galois group of a finite field
and identifies continuous first cohomology with the torsion coinvariants.
The last equality specifies the identification on every cocycle. -/
def GeometricEvaluationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k],
    let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
    IsZHatGenerator σ ∧
    ∀ (R : Type u) [CommRing R] (A : Rep.{u} R (Gal(AlgebraicClosure k/k))) [IsSmoothRep A],
      ∃ e : cohomology A 1 ≃+ AddCommGroup.torsion (A ⧸ LinearMap.range (A.ρ σ - 1)),
        ∀ z : cocycles A 1,
          (e ((cohomologyπ A 1).hom z)).val = Submodule.Quotient.mk (cocycleFun A z (fun _ => σ))

end Langlands.ProfiniteCohomology
