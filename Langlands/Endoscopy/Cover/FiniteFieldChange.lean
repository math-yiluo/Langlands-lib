import Langlands.Endoscopy.Cover.FiniteDescent
import Langlands.GroupScheme.Torus.TowerTransitivity

/-! # Transitivity of the finite descent maps in a tower of fields

For a tower `F ⊆ E ⊆ E' ⊆ K`, extension of scalars of characters and cocharacters, restriction of
χ-data, and the Weil action on the finite normal quotients are compatible with composition.
-/

noncomputable section

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.TransferFactor

universe u w

set_option backward.isDefEq.respectTransparency false

section Tower

variable (F E E' K : Type u) [Field F] [Field E] [Field E'] [Field K] [Algebra F E]
  [Algebra F E'] [Algebra F K] [Algebra E E'] [Algebra E K] [Algebra E' K]
  [IsScalarTower F E E'] [IsScalarTower F E K] [IsScalarTower F E' K] [IsScalarTower E E' K]

/-- Extension of scalars of characters is transitive in the tower `F ⊆ E ⊆ E' ⊆ K`. -/
theorem characterExtension_characterExtension (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (α : splitCharacters F E T) :
    characterExtension F E' K T (characterExtension F E E' T α) =
      characterExtension F E K T α :=
  StarActionFiniteStage.towerCharacterOf_towerCharacterOf (algebraBaseMap F E)
    (algebraBaseMap F E') (algebraBaseMap F K) (algebraBaseMap E E') (algebraBaseMap E' K)
    (algebraBaseMap E K) T (Lie.algebraBaseMap_tower (k := F) (K := E) (L := E'))
    (Lie.algebraBaseMap_tower (k := F) (K := E') (L := K))
    (Lie.algebraBaseMap_tower (k := F) (K := E) (L := K))
    (Lie.algebraBaseMap_tower (k := E) (K := E') (L := K)) α

/-- Extension of scalars of cocharacters is transitive in the tower `F ⊆ E ⊆ E' ⊆ K`. -/
theorem towerExtension_towerExtension (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)) :
    cocharacterLattice.towerExtension F E' K T (cocharacterLattice.towerExtension F E E' T ν) =
      cocharacterLattice.towerExtension F E K T ν :=
  StarActionFiniteStage.cocharacter_tower_tower (algebraBaseMap F E)
    (algebraBaseMap F E') (algebraBaseMap F K) (algebraBaseMap E E') (algebraBaseMap E' K)
    (algebraBaseMap E K) T (Lie.algebraBaseMap_tower (k := F) (K := E) (L := E'))
    (Lie.algebraBaseMap_tower (k := F) (K := E') (L := K))
    (Lie.algebraBaseMap_tower (k := F) (K := E) (L := K))
    (Lie.algebraBaseMap_tower (k := E) (K := E') (L := K)) ν

/-- Restriction of χ-data is transitive in the tower `F ⊆ E ⊆ E' ⊆ K`. -/
theorem chiRestriction_chiRestriction (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : splitCharacters F K T → Kˣ → ℂˣ) :
    chiRestriction F E E' T (chiRestriction F E' K T χ) = chiRestriction F E K T χ := by
  funext α x
  simp only [chiRestriction]
  rw [characterExtension_characterExtension]
  congr 1
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass]
  exact (IsScalarTower.algebraMap_apply E E' K _).symm

/-- The Weil actions on the finite normal quotients are compatible in the tower
`F ⊆ E ⊆ E' ⊆ K`. -/
theorem finiteWeilMap_finiteWeilMap [Normal F E] [Normal F E'] {W : Type w} [Group W]
    (q : W →* (K ≃ₐ[F] K)) :
    finiteWeilMap F E E' (finiteWeilMap F E' K q) = finiteWeilMap F E K q := by
  ext w x
  apply (algebraMap E K).injective
  change algebraMap E K (((q w).restrictNormal E').restrictNormal E x) =
    algebraMap E K ((q w).restrictNormal E x)
  rw [IsScalarTower.algebraMap_apply E E' K, AlgEquiv.restrictNormal_commutes,
    AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes,
    ← IsScalarTower.algebraMap_apply E E' K]

end Tower

/-- **Transitivity in a tower.** Extension of scalars of characters and cocharacters,
restriction of χ-data and the finite Weil maps are transitive in a tower `F ⊆ E ⊆ E' ⊆ K`. -/
theorem finiteFieldChange : FiniteFieldChangeStatement.{u, w} := by
  intro F E E' K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T
  exact ⟨characterExtension_characterExtension F E E' K T,
    towerExtension_towerExtension F E E' K T, chiRestriction_chiRestriction F E E' K T,
    fun W _ q => finiteWeilMap_finiteWeilMap F E E' K q⟩

end Langlands.Endoscopy.Cover
