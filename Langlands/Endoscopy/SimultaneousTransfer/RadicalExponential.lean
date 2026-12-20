import Langlands.Endoscopy.SimultaneousTransfer.LeviCoordinates

/-!
# Exponential coordinates on the rational points of a unipotent radical

For Levi coordinates `L`, the proposition `LeviCoordinates.ExpCoordinates L` asserts the
existence of coordinates `E : F ^ d ≃ₜ U` on the rational radical `U = L.chart.U` of the
parabolic chart, together with a linear identification of `F ^ d` with the radical Lie
algebra `Additive (lieKernel L.U F)`, such that

* `E 0 = 1` and `E (-x) = (E x)⁻¹`;
* the twisted Levi action `L.chart.adU y` and its inverse become the linear maps
  `Lie.targetMapLinear (L.action y).hom F` and `Lie.targetMapLinear (L.action y).inv F`;
* for every `y` there is a finite descending flag `W` of subspaces stable under
  `Lie.targetMapLinear (L.action y).hom F`, with `W 0 = ⊤` and `W N = ⊥`, along which
  multiplication is triangular with identity diagonal: perturbing both factors of a product by
  vectors of `W k` perturbs the coordinate of the product by their sum, modulo `W (k + 1)`.

In characteristic zero such coordinates are given by the exponential map of the unipotent
group `U` (Borel, *Linear algebraic groups*, 2nd ed., §7.3; Demazure–Gabriel, *Groupes
algébriques*, IV, §2, 4.1); the flag comes from the filtration of strictly upper triangular
matrices by superdiagonals in a faithful unitriangular representation.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme
open scoped PointInstances

universe u
variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]

namespace LeviCoordinates
variable {α : G ≅ G} {β : M ≅ M}

/-- The linear map induced by the Levi action of `y` on the radical Lie algebra, read in the
coordinates `e`. -/
def coordinateAction (L : LeviCoordinates α β) {d : ℕ}
    (e : Additive (lieKernel L.U F) ≃ₗ[F] (Fin d → F)) (y : rationalPoints M) :
    (Fin d → F) →ₗ[F] (Fin d → F) :=
  e.toLinearMap ∘ₗ Lie.targetMapLinear (L.action y).hom F ∘ₗ e.symm.toLinearMap

/-- Exponential coordinates on the rational radical, linearizing the Levi action and
triangular for the group law along an action-stable flag of subspaces. -/
def ExpCoordinates (L : LeviCoordinates α β) : Prop :=
  ∃ (d : ℕ) (e : Additive (lieKernel L.U F) ≃ₗ[F] (Fin d → F))
    (E : (Fin d → F) ≃ₜ L.chart.U),
    E 0 = 1 ∧ (∀ x, E (-x) = (E x)⁻¹) ∧
    (∀ y x, L.chart.adU y (E x) =
      E (e (Lie.targetMapLinear (L.action y).hom F (e.symm x)))) ∧
    (∀ y x, (L.chart.adU y).symm (E x) =
      E (e (Lie.targetMapLinear (L.action y).inv F (e.symm x)))) ∧
    ∀ y : rationalPoints M, ∃ (N : ℕ) (W : ℕ → Submodule F (Fin d → F)),
      W 0 = ⊤ ∧ W N = ⊥ ∧ Antitone W ∧
      (∀ k, (W k).map (L.coordinateAction e y) = W k) ∧
      ∀ k a b wa wb, wa ∈ W k → wb ∈ W k →
        E.symm (E (a + wa) * E (b + wb)) - E.symm (E a * E b) - (wa + wb) ∈ W (k + 1)

end LeviCoordinates

end Langlands.Endoscopy.SimultaneousTransfer
