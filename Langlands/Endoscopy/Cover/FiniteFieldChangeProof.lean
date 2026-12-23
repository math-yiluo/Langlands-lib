import Langlands.Endoscopy.Cover.FiniteDescent
import Langlands.GroupScheme.Dynamic.PresentationComparison

/-! # Transitivity of the finite descent maps in a tower of fields

For fields `F ⊆ E ⊆ E' ⊆ K`, extension of scalars of characters and cocharacters of a commutative
group scheme over `F`, restriction of χ-data and the Weil action on the finite normal quotients
are transitive. The scheme-theoretic part is the associativity of the comparison isomorphisms
`(T_{S₁})_{S₂} ≅ T_{S₂}` between the iterated pullback along `S₂ → S₁ → B` and the direct
pullback along `S₂ → B` (`Descent.commPullbackComparison`, `Dynamic.pullbackComparison_tower`).
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme

universe u w

section Schemes

variable {B S₁ S₂ S₃ : Scheme.{u}}

/-- The tower isomorphism `T_c ≅ (T_b)_j` used by `StarActionFiniteStage.towerCharacterOf` is the
inverse of the comparison `(T_b)_j ≅ T_c` of `Descent.commPullbackComparison`. -/
theorem towerIsoOf_eq_commPullbackComparison_symm (b : S₁ ⟶ B) (j : S₂ ⟶ S₁) (c : S₂ ⟶ B)
    (hc : j ≫ b = c) (T : CommGroupScheme B) :
    StarActionFiniteStage.towerIsoOf b j T c hc =
      (Descent.commPullbackComparison b j c hc T).symm := by
  subst hc
  apply Iso.ext
  simp [StarActionFiniteStage.towerIsoOf, StarActionFiniteStage.towerIso,
    Descent.commPullbackComparison, Descent.pullbackComparison, CommGroupScheme.isoOfGroupIso]

/-- Associativity of the comparisons between iterated and direct pullbacks of a commutative
group scheme along `S₃ → S₂ → S₁ → B`. -/
theorem commPullbackComparison_tower (b₁ : S₁ ⟶ B) (j₁₂ : S₂ ⟶ S₁) (b₂ : S₂ ⟶ B)
    (h₁₂ : j₁₂ ≫ b₁ = b₂) (j₂₃ : S₃ ⟶ S₂) (j₁₃ : S₃ ⟶ S₁) (b₃ : S₃ ⟶ B)
    (h₂₃ : j₂₃ ≫ b₂ = b₃) (h₁₃ : j₁₃ ≫ b₁ = b₃) (h : j₂₃ ≫ j₁₂ = j₁₃)
    (T : CommGroupScheme B) :
    (CommGroupScheme.baseChange j₂₃).map (Descent.commPullbackComparison b₁ j₁₂ b₂ h₁₂ T).hom ≫
        (Descent.commPullbackComparison b₂ j₂₃ b₃ h₂₃ T).hom =
      (Descent.commPullbackComparison j₁₂ j₂₃ j₁₃ h
          ((CommGroupScheme.baseChange b₁).obj T)).hom ≫
        (Descent.commPullbackComparison b₁ j₁₃ b₃ h₁₃ T).hom :=
  congrArg Additive.ofMul
    (Dynamic.pullbackComparison_tower (G := T.toGrp) b₁ j₁₂ b₂ h₁₂ j₂₃ j₁₃ b₃ h h₁₃ h₂₃)

/-- Transitivity of the tower lattice map of characters along `S₃ → S₂ → S₁ → B`. -/
theorem towerCharacterOf_towerCharacterOf (b₁ : S₁ ⟶ B) (j₁₂ : S₂ ⟶ S₁) (b₂ : S₂ ⟶ B)
    (h₁₂ : j₁₂ ≫ b₁ = b₂) (j₂₃ : S₃ ⟶ S₂) (j₁₃ : S₃ ⟶ S₁) (b₃ : S₃ ⟶ B)
    (h₂₃ : j₂₃ ≫ b₂ = b₃) (h₁₃ : j₁₃ ≫ b₁ = b₃) (h : j₂₃ ≫ j₁₂ = j₁₃)
    (T : CommGroupScheme B) (χ : characterLattice ((CommGroupScheme.baseChange b₁).obj T)) :
    StarActionFiniteStage.towerCharacterOf b₂ j₂₃ T b₃ h₂₃
        (StarActionFiniteStage.towerCharacterOf b₁ j₁₂ T b₂ h₁₂ χ) =
      StarActionFiniteStage.towerCharacterOf b₁ j₁₃ T b₃ h₁₃ χ := by
  have key := commPullbackComparison_tower b₁ j₁₂ b₂ h₁₂ j₂₃ j₁₃ b₃ h₂₃ h₁₃ h T
  have hE : (Descent.commPullbackComparison j₁₂ j₂₃ j₁₃ h
      ((CommGroupScheme.baseChange b₁).obj T)).hom =
      (CommGroupScheme.baseChange j₂₃).map (Descent.commPullbackComparison b₁ j₁₂ b₂ h₁₂ T).hom ≫
        (Descent.commPullbackComparison b₂ j₂₃ b₃ h₂₃ T).hom ≫
          (Descent.commPullbackComparison b₁ j₁₃ b₃ h₁₃ T).inv := by
    rw [← Category.assoc, key, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [StarActionFiniteStage.towerCharacterOf, towerIsoOf_eq_commPullbackComparison_symm,
    Iso.symm_hom]
  rw [characterLattice.baseChange_precomp,
    Descent.characterBaseChange_tower j₁₂ j₂₃ j₁₃ h, hE]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc, Iso.inv_hom_id_assoc]

/-- Transitivity of extension of cocharacters along `S₃ → S₂ → S₁ → B`, followed by the
comparisons with the direct pullbacks. -/
theorem cocharacterBaseChange_tower_tower (b₁ : S₁ ⟶ B) (j₁₂ : S₂ ⟶ S₁) (b₂ : S₂ ⟶ B)
    (h₁₂ : j₁₂ ≫ b₁ = b₂) (j₂₃ : S₃ ⟶ S₂) (j₁₃ : S₃ ⟶ S₁) (b₃ : S₃ ⟶ B)
    (h₂₃ : j₂₃ ≫ b₂ = b₃) (h₁₃ : j₁₃ ≫ b₁ = b₃) (h : j₂₃ ≫ j₁₂ = j₁₃)
    (T : CommGroupScheme B) (ν : cocharacterLattice ((CommGroupScheme.baseChange b₁).obj T)) :
    cocharacterLattice.baseChange j₂₃ ((CommGroupScheme.baseChange b₂).obj T)
        (cocharacterLattice.baseChange j₁₂ ((CommGroupScheme.baseChange b₁).obj T) ν ≫
          (Descent.commPullbackComparison b₁ j₁₂ b₂ h₁₂ T).hom) ≫
        (Descent.commPullbackComparison b₂ j₂₃ b₃ h₂₃ T).hom =
      cocharacterLattice.baseChange j₁₃ ((CommGroupScheme.baseChange b₁).obj T) ν ≫
        (Descent.commPullbackComparison b₁ j₁₃ b₃ h₁₃ T).hom := by
  rw [cocharacterLattice.baseChange_comp, Category.assoc,
    commPullbackComparison_tower b₁ j₁₂ b₂ h₁₂ j₂₃ j₁₃ b₃ h₂₃ h₁₃ h T, ← Category.assoc,
    Descent.cocharacterBaseChange_tower j₁₂ j₂₃ j₁₃ h]

end Schemes

section Fields

variable (F E K : Type u) [Field F] [Field E] [Field K] [Algebra F E] [Algebra F K]
  [Algebra E K] [IsScalarTower F E K] (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- `cocharacterLattice.towerExtension` is base change followed by the comparison with the direct
pullback. -/
theorem towerExtension_eq_comp (ν : cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)) :
    cocharacterLattice.towerExtension F E K T ν =
      cocharacterLattice.baseChange (algebraBaseMap E K)
          ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T) ν ≫
        (Descent.commPullbackComparison (algebraBaseMap F E) (algebraBaseMap E K)
          (algebraBaseMap F K) (Lie.algebraBaseMap_tower (k := F) (K := E) (L := K)) T).hom := by
  change _ ≫ (StarActionFiniteStage.towerIsoOf _ _ _ _ _).symm.hom = _
  rw [towerIsoOf_eq_commPullbackComparison_symm, Iso.symm_symm_eq]

end Fields

/-- `FiniteFieldChangeStatement`: extension of scalars of characters and cocharacters,
restriction of χ-data and the Weil action on the finite normal quotients are transitive in a
tower `F ⊆ E ⊆ E' ⊆ K`. -/
theorem finiteFieldChange_via_pullbackComparison : FiniteFieldChangeStatement.{u, w} := by
  intro F E E' K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T
  have hchar : ∀ α, characterExtension F E' K T (characterExtension F E E' T α) =
      characterExtension F E K T α := fun α =>
    towerCharacterOf_towerCharacterOf (algebraBaseMap F E) (algebraBaseMap E E')
      (algebraBaseMap F E') _ (algebraBaseMap E' K) (algebraBaseMap E K) (algebraBaseMap F K) _ _
      (Lie.algebraBaseMap_tower (k := E) (K := E') (L := K)) T α
  refine ⟨hchar, ?_, ?_, ?_⟩
  · intro ν
    rw [towerExtension_eq_comp F E E' T, towerExtension_eq_comp F E' K T,
      towerExtension_eq_comp F E K T]
    exact cocharacterBaseChange_tower_tower (algebraBaseMap F E) (algebraBaseMap E E')
      (algebraBaseMap F E') _ (algebraBaseMap E' K) (algebraBaseMap E K) (algebraBaseMap F K) _ _
      (Lie.algebraBaseMap_tower (k := E) (K := E') (L := K)) T ν
  · intro χ
    funext α x
    simp only [chiRestriction]
    rw [hchar]
    congr 1
    ext
    simp only [Units.coe_map, MonoidHom.coe_ofClass]
    exact (IsScalarTower.algebraMap_apply E E' K _).symm
  · intro W _ q
    ext w x
    apply (algebraMap E K).injective
    change algebraMap E K (((q w).restrictNormal E').restrictNormal E x) =
      algebraMap E K ((q w).restrictNormal E x)
    rw [IsScalarTower.algebraMap_apply E E' K, AlgEquiv.restrictNormal_commutes,
      AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictNormal_commutes,
      ← IsScalarTower.algebraMap_apply E E' K]

end Langlands.Endoscopy.Cover
