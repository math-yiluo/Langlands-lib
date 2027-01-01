import Langlands.Endoscopy.Classification.LocalPrincipalNonsplitWing
import Langlands.Endoscopy.Classification.LocalPrincipalOrdinaryLifts

/-! # Geometric image and Galois action in the even orthogonal coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme EvenOrthogonal.MatrixModel SimultaneousTransfer SelfDualBlocks
open GaloisPointComparison
open scoped PointInstances Classical
universe u v

local instance (m : ℕ) : Nonempty (Coord m) := ⟨mid m⟩

/-- In a split basis of the binary plane the geometric points realize
exactly the even ordinary matrices. The coefficient action is accompanied
by the middle swap precisely for automorphisms moving the chosen root. -/
def EvenActionStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] [CharZero F]
    {K : Type v} [NormedField K] [NormedAlgebra F K] [IsAlgClosure F K] [CharZero K]
    (e : AlgebraicClosure F ≃ₐ[F] K) (m : ℕ) (d : Fˣ) (r : K) (hr : r ≠ 0),
    r ^ 2 = algebraMap F K d →
    let H := scheme m d
    let B := wingBasis m r hr
    let f := fun σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F => (e.symm.trans σ).trans e
    ∃ ρ : rationalPoints (geometricGroup H) →* GeneralLinear (2 * (m+1)) K,
      (∀ x, ρ x = B⁻¹ * evenGeometricMatrix e.toAlgHom m d x * B) ∧
      (∀ g, g ∈ ρ.range ↔ ordinaryMatrices (m+1) K .even g) ∧
      ((∃ σ, f σ r ≠ r) ↔ ∀ x : F, x ^ 2 ≠ (d : F)) ∧
      (∀ σ z, ‖f σ z‖ = ‖z‖) ∧
      ∀ σ x, let c : GeneralLinear (2 * (m+1)) K := if f σ r = r then 1 else monomial (Equiv.swap (mid m) (mid' m)) 1
             ρ (rationalConjugate F (AlgebraicClosure F) H σ x) =
               c⁻¹ * Matrix.GeneralLinearGroup.map (f σ).toAlgHom.toRingHom (ρ x) * c

end Langlands.Endoscopy.Classification.PrincipalCuts
