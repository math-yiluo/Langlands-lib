import Langlands.Shimura.PEL.HarrisKottwitzLefschetzFrobenius

/-! # Cohomological pullback through a model's closed fibre -/

noncomputable section

universe u wY wR

namespace Langlands.Shimura.PEL.HarrisKottwitz

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Opposite
open Langlands.Geometry EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {M X Y : Scheme.{u}}
  [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

local notation "I[" f "]" => inverseImage f R

/-- For an endomorphism over the intermediate scheme, the cohomology pullback
with coefficients fetched along two projections agrees with the pullback with
coefficients fetched along their composite. -/
theorem modelCohomologyPullback_paste (c : X ⟶ M) (p : Y ⟶ X) (q : Y ⟶ M)
    (hpq : p ≫ c = q) (g : Y ⟶ Y) (hg : g ≫ p = p) (hgq : g ≫ q = q)
    (L : ModuleSheaf M R) (n : ℕ) :
    let e := (projectionInverseImageIso R c q p hpq).hom.app L
    modelCohomologyPullback (I[c].obj L) n g hg ≫ (cohomology Y R n).map e =
      (cohomology Y R n).map e ≫ modelCohomologyPullback L n g hgq := by
  dsimp only
  simp only [modelCohomologyPullback, cohomologyPullbackWithCoefficients, Category.assoc]
  rw [cohomologyPullback_naturality_assoc, ← (cohomology Y R n).map_comp,
    ← (cohomology Y R n).map_comp]
  exact congrArg (fun t => (cohomologyPullback g R n).app _ ≫ (cohomology Y R n).map t)
    (projectionInverseImageIso_paste R c q q p g p hpq hgq hpq hg L).symm

end Langlands.Shimura.PEL.HarrisKottwitz
