import Langlands.Stabilization.Descent.DescentPartition
import Langlands.Stabilization.Descent.NonstandardPlaces
import Langlands.Stabilization.Conventions.ExceptionalPlaces

/-! # Residue bounds on the two systems in the common torus -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent

open Global Global.CompletionPadic GeometricCoefficients StableParameters
open Endoscopy.Nonstandard Endoscopy.Weighted Nonstandard DescentGeometry

/-- The numerical clause of MW VI.1.1 at one place of the initial triplet. -/
def DescentGeometry.AmbientPrime {F : Type} [Field F] [NumberField F]
    (X : Triplet F) (v : FinitePlace F) : Prop :=
  letI := X.group.reductive.isAffineHom
  Conventions.mwLargePrime (Conventions.absoluteRank X.group.G)
    (Conventions.lieDimension X.group.G) v

/-- Rank and dimension comparisons before imposing the local inequality,
then both numerical bounds and all the units at the original place. -/
def DescentRowPrimesStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    {P : A.Parameters} {p : Pair P.source} {G B : Pinned F} {T : Triple G B}
    (R : Row P p T), R.Realized →
    letI := A.X.group.reductive.isAffineHom
    Module.finrank ℤ G.datum.X ≤ Module.finrank ℤ (R.lattice R.left) ∧
    Module.finrank ℤ B.datum.X ≤ Module.finrank ℤ (R.lattice R.left) ∧
    Module.finrank ℤ (R.lattice R.left) ≤ Conventions.absoluteRank A.X.group.G ∧
    Module.finrank F G.lie ≤ Conventions.lieDimension A.X.group.G ∧
    Module.finrank F B.lie ≤ Conventions.lieDimension A.X.group.G ∧
    ∀ v : FinitePlace F, AmbientPrime A.X v →
      threshold G * completionDegree v + 1 < residuePrime v ∧
      threshold B * completionDegree v + 1 < residuePrime v ∧
      ∀ j, 0 < (R.ambient j).toRoot.period ∧
        (R.ambient j).toRoot.period < residuePrime v ∧
        ((R.partner j).toRoot.scale = 1 ∨ (R.partner j).toRoot.scale = 2) ∧
        IsScaleUnit v (T.b j)

end Langlands.Stabilization.Descent
