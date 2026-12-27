import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.Reductive.Semisimple
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Finiteness of real semisimple group orbits at fixed adjoint polynomial -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- In a semisimple real algebraic group the characteristic polynomial of the
twisted adjoint action determines a finite set of real twisted classes. -/
def RealAdjointFiberStatement
    {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (τ : G ≅ G) (c : Polynomial ℝ) : Prop :=
  IsSemisimple G →
  let O := fun p => Set.range fun g => (rationalTwist τ).conj g p
  (O '' {p | (adjointDifferential τ p).charpoly = c}).Finite

#check RealAdjointFiberStatement

end Langlands.Stabilization.Local.WeightedReal
