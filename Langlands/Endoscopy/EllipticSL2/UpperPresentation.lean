import Langlands.Endoscopy.EllipticSL2.ModelPinning
import Langlands.Endoscopy.EllipticSL2.UpperRational
import Langlands.GroupScheme.SpecialLinearPointTopology

/-! # The upper splitting of the derived cover for the elliptic binary torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open Data.SL2EllipticTorus SpecialLinear.BinaryRoot GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj MatrixGroups

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "S" => SpecialLinear.groupScheme (Fin 2) A
local notation "SK" => SpecialLinear.groupScheme (Fin 2) (CommRingCat.of K)
local notation "bc" => algebraBaseMap F K

/-- Evaluate the entries either after projecting the pullback point or in the
special linear model over the larger field. -/
theorem matrix_basePoints (x : rationalPoints ((GroupScheme.baseChange bc).obj (S))) :
    SpecialLinear.affinePointsEquiv (Fin 2) A R (basePoints F K (S) x) =
      rationalMatrixEquiv K (x ≫ (SpecialLinear.baseChangeModelIso (Fin 2) bc).hom.hom.hom) := by
  rw [basePoints_eq_baseChangeCoeffEquiv]
  change _ = Matrix.SpecialLinearGroup.map _
    (SpecialLinear.pointsEquiv (Fin 2) (CommRingCat.of K) _
      (x ≫ (SpecialLinear.baseChangeModelIso (Fin 2) bc).hom.hom.hom))
  rw [SpecialLinear.pointsEquiv_baseChangeModelIso_hom]
  ext i j
  rw [SpecialLinear.affinePointsEquiv_entry_evaluation, affinePointEvaluation,
    baseChangeCoeffEquiv_left]
  change _ = (Scheme.ΓSpecIso (CommRingCat.of K)).hom
    (SpecialLinear.pointsEquiv (Fin 2) A _ (baseChangePointsEquiv bc (S) _ x) i j)
  rw [SpecialLinear.pointsEquiv_apply_apply]
  rfl

/-- The point representation obtained from a ground-field model recovers the split matrix. -/
theorem binaryModelIso_matrix {G : GroupScheme (Spec (CommRingCat.of F))}
    (f : S ≅ G) (z : rationalPoints (SK)) :
    SpecialLinear.affinePointsEquiv (Fin 2) A R (affinePointsTarget G f.inv R
      (basePoints F K G (z ≫ (binaryModelIso K f).hom.hom.hom))) = rationalMatrixEquiv K z := by
  rw [← basePoints_target, matrix_basePoints]
  let E := SpecialLinear.baseChangeModelIso (Fin 2) bc
  have he : (binaryModelIso K f).hom ≫ (GroupScheme.baseChange bc).map f.inv ≫ E.hom = 𝟙 _ := by
    change (E.inv ≫ (GroupScheme.baseChange bc).map f.hom) ≫ _ = _
    rw [Category.assoc, ← Category.assoc ((GroupScheme.baseChange bc).map f.hom),
      ← Functor.map_comp, f.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
      E.inv_hom_id]
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom,
    ← Grp.comp_hom_hom, he, Grp.id_hom_hom, Category.comp_id]

variable [CharZero F] {d : F} [Fact (¬ IsSquare d)]

local notation "ch" => ellipticChoice F d
local notation "C" => AlgebraicFundamentalGroup.Choice.cover (ch)

attribute [local instance] coverAffine coverSmooth

/-- The simple root of the upper model on the actual derived cover. -/
theorem exists_cover_upperRootModel :
    ∃ pin : GaloisPinningData F K (C), Nonempty (UpperRootModel pin (coverMatrix d K)) := by
  let := isIso_derivedProjection F (ch) (SpecialLinear.isSimplyConnected (Fin 2) F)
  let f := (asIso ((ch).covering ≫ (ch).derivedInclusion)).symm
  exact exists_upperRootModel_of_iso (coverMatrix d K) f (binaryModelIso_matrix f)

/-- Upper pinning coordinates on the cover, for any rational scaling. -/
theorem exists_cover_upperRootCoordinates [CharZero K] (t : Fˣ) :
    ∃ (pin : GaloisPinningData F K (C)) (a : pin.toSplitPinning.base.support),
      Nonempty (UpperRootCoordinates pin (coverMatrix d K) t a) := by
  obtain ⟨pin, ⟨m⟩⟩ := exists_cover_upperRootModel (d := d) (K := K)
  let r := m.coordinates t
  exact ⟨{pin with pinning := r.1}, m.a, ⟨r.2⟩⟩

/-- The upper rational splitting and ordered conjugation for the given embedding
and scaling unit. -/
def upperPresentation [CharZero K] [IsSepClosure F K] (τ : Extension d →ₐ[F] K) (t : Fˣ) :
    UpperRootPresentation τ t :=
  Classical.choice (by
    obtain ⟨pin, a, ⟨r⟩⟩ := exists_cover_upperRootCoordinates (d := d) (K := K) t
    exact ⟨r.presentation τ⟩)

end Langlands.Endoscopy.EllipticSL2
