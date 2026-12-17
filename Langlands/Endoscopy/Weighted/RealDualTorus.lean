import Langlands.Endoscopy.Weighted.DualCenterCoordinates
import Langlands.Endoscopy.Nonstandard.AnnihilatorIndex

/-! # Real directions of a subgroup in a complex dual torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

/-- Real cocharacters of the dual torus in coordinates on its character lattice. -/
abbrev DualDirections (D : BasedDatum) := D.Y →+ ℝ

/-- All integral characters vanishing on the given real directions. -/
def vanishingLattice (D : BasedDatum) (U : Submodule ℝ (DualDirections D)) : AddSubgroup D.Y where
  carrier := {y | ∀ v ∈ U, v y = 0}
  zero_mem' := fun v _ => map_zero v
  add_mem' := fun {x y} hx hy v hv => by rw [map_add, hx v hv, hy v hv, zero_add]
  neg_mem' := fun {x} hx v hv => by rw [map_neg, hx v hv, neg_zero]

/-- Complex points of the smallest subtorus containing the prescribed directions. -/
def realSubtorus (D : BasedDatum) (U : Submodule ℝ (DualDirections D)) : Subgroup (DualTorus D) :=
  latticeAnnihilator (vanishingLattice D U)

/-- Real directions satisfying all integral character equations of `S`. -/
def torusDirections (D : BasedDatum) (S : Subgroup (DualTorus D)) : Submodule ℝ (DualDirections D) where
  carrier := {v | ∀ y : D.Y, (∀ t ∈ S, t (.ofAdd y) = 1) → v y = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {v w} hv hw y hy => by simp [hv y hy, hw y hy]
  smul_mem' := fun r v hv y hy => by simp [hv y hy]

/-- Differential of the torus map given by restriction of characters along `f`. -/
def restrictDirections {D B : BasedDatum} (f : B.Y →+ D.Y) :
    DualDirections D →ₗ[ℝ] DualDirections B where
  toFun v := v.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Subgroups defined by integral character equations. -/
def IsTorusKernel (D : BasedDatum) (S : Subgroup (DualTorus D)) : Prop :=
  ∃ A : AddSubgroup D.Y, S = latticeAnnihilator A

/-- Passage from real sums to products of algebraic tori and compatibility with
projection. The final clause detects the finite index required for ellipticity. -/
def RealDualTorusStatement (D B : BasedDatum.{0,0,0}) : Prop :=
  (∀ U V, realSubtorus D (U ⊔ V) = realSubtorus D U ⊔ realSubtorus D V) ∧
  (∀ (f : B.Y →+ D.Y) U,
    (realSubtorus D U).map (dualProjection (D := D) (E := B) f) =
      realSubtorus B (U.map (restrictDirections (D := D) (B := B) f))) ∧
  (∀ A : AddSubgroup D.Y,
    vanishingLattice D (torusDirections D (latticeAnnihilator A)) = latticeSaturation A) ∧
  ∀ S : Subgroup (DualTorus D), IsTorusKernel D S →
    dualNeutral D S = realSubtorus D (torusDirections D S) ∧
    ∀ R : Subgroup (DualTorus D), IsTorusKernel D R →
      (R.relIndex S ≠ 0 ↔ torusDirections D S ≤ torusDirections D R)

end Langlands.Endoscopy.Weighted
