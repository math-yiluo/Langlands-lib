import Langlands.Endoscopy.SimultaneousTransfer.AlgebraicOrbit
import Langlands.GroupScheme.MatrixRepresentation.ComponentConstant
import Langlands.GroupScheme.Lie.RepresentationDifferential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Real twisted classes at fixed characteristic polynomial -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme.MatrixRepresentation
open scoped CategoryTheory.MonObj Matrix

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- A matrix representation with nondegenerate trace form and an intertwining
matrix gives a finite twisted orbit cover at fixed characteristic polynomial. -/
def RealMatrixFiberStatement
    {G : GroupScheme (Spec (CommRingCat.of ℝ))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (τ : G ≅ G) {n : ℕ} (ρ : MatrixRepresentation G (Fin n))
    (A : GL (Fin n) ℝ) (c : Polynomial ℝ) : Prop :=
  let H := GeneralLinear.groupScheme (Fin n) (CommRingCat.of ℝ)
  let a : rationalPoints H := generalLinearRationalEquiv.symm A
  let O := fun p => Set.range fun g => (rationalTwist τ).conj g p
  τ.hom ≫ ρ = ρ ≫ (H.innerIso a).hom →
  (∀ X : lieKernel G ℝ, (∀ Y : lieKernel G ℝ,
    Matrix.trace (ρ.tangentMatrix ℝ X * ρ.tangentMatrix ℝ Y) = 0) → X = 1) →
  (O '' {p | (ρ.rationalMatrix p * A : GL (Fin n) ℝ).val.charpoly = c}).Finite

#check RealMatrixFiberStatement

end Langlands.Stabilization.Local.WeightedReal
