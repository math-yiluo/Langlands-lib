import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Transitivity of lattice extension along towers of base changes -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

/-- A point of a base change is determined by its projection to the original scheme. -/
theorem baseChangePoint_ext {S S' : Scheme.{u}} (b : S' ⟶ S) (G : GroupScheme S) {U : Over S'}
    {p q : U ⟶ ((GroupScheme.baseChange b).obj G).X}
    (h : p.left ≫ pullback.fst G.X.hom b = q.left ≫ pullback.fst G.X.hom b) : p = q :=
  (baseChangePointsEquiv b G U).injective (Over.OverMorphism.ext (by simpa using h))

namespace StarActionFiniteStage

section Tower

variable {B SL SK : Scheme.{u}} (bL : SL ⟶ B) (j : SK ⟶ SL) (T : CommGroupScheme B)
  (bK : SK ⟶ B) (hc : j ≫ bL = bK)

/-- The inverse tower isomorphism `(T_L)_K ≅ T_K` followed by the projection to `T` is the
composite of the two projections. -/
theorem towerIsoOf_inv_left_fst :
    (CommGroupScheme.groupHom (towerIsoOf bL j T bK hc).inv).hom.hom.left ≫
        pullback.fst T.X.hom bK =
      pullback.fst ((CommGroupScheme.baseChange bL).obj T).X.hom j ≫ pullback.fst T.X.hom bL := by
  subst hc
  have hinv : CommGroupScheme.groupHom (towerIsoOf bL j T (j ≫ bL) rfl).inv =
      (baseChangeCompIso bL j T.toGrp).inv := by
    simp only [towerIsoOf, towerIso, eqToIso_refl, Iso.refl_trans]
    rfl
  rw [hinv]
  exact baseChangeCompIso_inv_fst bL j T.toGrp

/-- The tower isomorphism `T_K ≅ (T_L)_K` followed by the two projections to `T` is the
projection of `T_K` to `T`. -/
theorem towerIsoOf_hom_left_fst :
    (CommGroupScheme.groupHom (towerIsoOf bL j T bK hc).hom).hom.hom.left ≫
        pullback.fst ((CommGroupScheme.baseChange bL).obj T).X.hom j ≫ pullback.fst T.X.hom bL =
      pullback.fst T.X.hom bK := by
  rw [← towerIsoOf_inv_left_fst bL j T bK hc, ← Category.assoc, ← Over.comp_left,
    ← Grp.comp_hom_hom]
  change (CommGroupScheme.groupHom ((towerIsoOf bL j T bK hc).hom ≫
    (towerIsoOf bL j T bK hc).inv)).hom.hom.left ≫ pullback.fst T.X.hom bK = _
  rw [Iso.hom_inv_id]
  rfl

/-- A point of `T_K` and the point of `T_L` that it defines through the tower isomorphism have
the same projection to `T`. -/
theorem towerPoint_left_fst (U : Over SK)
    (y : U ⟶ ((CommGroupScheme.baseChange bK).obj T).X) :
    (baseChangePointsEquiv j ((CommGroupScheme.baseChange bL).obj T).toGrp U
        (y ≫ (CommGroupScheme.groupHom (towerIsoOf bL j T bK hc).hom).hom.hom)).left ≫
        pullback.fst T.X.hom bL =
      y.left ≫ pullback.fst T.X.hom bK := by
  rw [baseChangePointsEquiv_left, Over.comp_left, Category.assoc, Category.assoc,
    towerIsoOf_hom_left_fst]

/-- On points, the tower character is the original character at the point defined through the
tower isomorphism. -/
theorem towerCharacterOf_points (χ : characterLattice ((CommGroupScheme.baseChange bL).obj T))
    (U : Over SK) (y : U ⟶ ((CommGroupScheme.baseChange bK).obj T).X) :
    Gm.pointsEquiv SK U
        (y ≫ (CommGroupScheme.groupHom (towerCharacterOf bL j T bK hc χ)).hom.hom) =
      Gm.pointsEquiv SL ((Over.map j).obj U)
        (baseChangePointsEquiv j ((CommGroupScheme.baseChange bL).obj T).toGrp U
            (y ≫ (CommGroupScheme.groupHom (towerIsoOf bL j T bK hc).hom).hom.hom) ≫
          (CommGroupScheme.groupHom χ).hom.hom) :=
  (congrArg (Gm.pointsEquiv SK U)
    (comp_groupHom_comp y (towerIsoOf bL j T bK hc).hom
      (characterLattice.baseChange j _ χ))).trans
    (characterLattice_baseChange_points j ((CommGroupScheme.baseChange bL).obj T) χ U
      (y ≫ (CommGroupScheme.groupHom (towerIsoOf bL j T bK hc).hom).hom.hom))

end Tower

section Transitivity

variable {B S₁ S₂ S₃ : Scheme.{u}} (b₁ : S₁ ⟶ B) (b₂ : S₂ ⟶ B) (b₃ : S₃ ⟶ B)
  (j₁ : S₂ ⟶ S₁) (j₂ : S₃ ⟶ S₂) (j₃ : S₃ ⟶ S₁) (T : CommGroupScheme B)
  (hc₁ : j₁ ≫ b₁ = b₂) (hc₂ : j₂ ≫ b₂ = b₃) (hc₃ : j₃ ≫ b₁ = b₃)

/-- **Transitivity of the tower character map.** For `S₃ → S₂ → S₁ → B`, extending a
character of `T_{S₁}` to `T_{S₂}` and then to `T_{S₃}` is extending it to `T_{S₃}` directly. -/
theorem towerCharacterOf_towerCharacterOf (hj : j₂ ≫ j₁ = j₃)
    (χ : characterLattice ((CommGroupScheme.baseChange b₁).obj T)) :
    towerCharacterOf b₂ j₂ T b₃ hc₂ (towerCharacterOf b₁ j₁ T b₂ hc₁ χ) =
      towerCharacterOf b₁ j₃ T b₃ hc₃ χ := by
  subst hj
  apply characterLattice.ext_points
  intro U y
  rw [towerCharacterOf_points b₂ j₂ T b₃ hc₂, towerCharacterOf_points b₁ j₁ T b₂ hc₁,
    towerCharacterOf_points b₁ (j₂ ≫ j₁) T b₃ hc₃]
  let h : (Over.map j₁).obj ((Over.map j₂).obj U) ⟶ (Over.map (j₂ ≫ j₁)).obj U :=
    Over.homMk (𝟙 U.left) (by simp)
  have hz : baseChangePointsEquiv j₁ ((CommGroupScheme.baseChange b₁).obj T).toGrp
        ((Over.map j₂).obj U)
        (baseChangePointsEquiv j₂ ((CommGroupScheme.baseChange b₂).obj T).toGrp U
            (y ≫ (CommGroupScheme.groupHom (towerIsoOf b₂ j₂ T b₃ hc₂).hom).hom.hom) ≫
          (CommGroupScheme.groupHom (towerIsoOf b₁ j₁ T b₂ hc₁).hom).hom.hom) =
      h ≫ baseChangePointsEquiv (j₂ ≫ j₁) ((CommGroupScheme.baseChange b₁).obj T).toGrp U
        (y ≫ (CommGroupScheme.groupHom (towerIsoOf b₁ (j₂ ≫ j₁) T b₃ hc₃).hom).hom.hom) := by
    apply baseChangePoint_ext b₁ T.toGrp
    rw [towerPoint_left_fst b₁ j₁ T b₂ hc₁, towerPoint_left_fst b₂ j₂ T b₃ hc₂, Over.comp_left,
      Category.assoc, towerPoint_left_fst b₁ (j₂ ≫ j₁) T b₃ hc₃]
    simp [h]
  rw [hz, Category.assoc, Gm.pointsEquiv_naturality]
  change Units.map (𝟙 U.left : U.left ⟶ U.left).appTop.hom.toMonoidHom _ = _
  simp

/-- On points of `𝔾_m`, base change along `j` keeps the unit. -/
theorem gm_baseChangePoint_points (j : S₂ ⟶ S₁) (U : Over S₂) (x : U ⟶ (Gm S₂).X) :
    Gm.pointsEquiv S₁ ((Over.map j).obj U)
        (baseChangePointsEquiv j (Gm S₁).toGrp U (x ≫ (Gm.baseChangeIso j).inv.hom.hom)) =
      Gm.pointsEquiv S₂ U x :=
  Gm.baseChangeUnitsEquiv_baseChangeIso_inv j U x

/-- On points, the base change of a cocharacter is the cocharacter at the base-changed unit. -/
theorem cocharacter_baseChange_points_left (j : S₂ ⟶ S₁) (L : CommGroupScheme S₁)
    (ν : cocharacterLattice L) (U : Over S₂) (x : U ⟶ (Gm S₂).X) :
    (x ≫ (CommGroupScheme.groupHom (cocharacterLattice.baseChange j L ν)).hom.hom).left ≫
        pullback.fst L.X.hom j =
      (baseChangePointsEquiv j (Gm S₁).toGrp U (x ≫ (Gm.baseChangeIso j).inv.hom.hom)).left ≫
        (CommGroupScheme.groupHom ν).hom.hom.left := by
  have h := congrArg (fun p => p.left)
    (Dynamic.baseChangePointsEquiv_baseChangeCocharacter j (CommGroupScheme.groupHom ν) U x)
  rw [cocharacterLattice.groupHom_baseChange_dynamic]
  simpa only [baseChangePointsEquiv_left, Over.comp_left] using h

/-- On points, the tower cocharacter projects to `T` as the original cocharacter at the
base-changed unit does. -/
theorem towerCocharacter_points_left
    (ν : cocharacterLattice ((CommGroupScheme.baseChange b₁).obj T)) (U : Over S₂)
    (x : U ⟶ (Gm S₂).X) :
    (x ≫ (CommGroupScheme.groupHom (cocharacterLattice.congr (towerIsoOf b₁ j₁ T b₂ hc₁).symm
        (cocharacterLattice.baseChange j₁ _ ν))).hom.hom).left ≫ pullback.fst T.X.hom b₂ =
      (baseChangePointsEquiv j₁ (Gm S₁).toGrp U (x ≫ (Gm.baseChangeIso j₁).inv.hom.hom) ≫
        (CommGroupScheme.groupHom ν).hom.hom).left ≫ pullback.fst T.X.hom b₁ := by
  have h1 := cocharacter_baseChange_points_left j₁ ((CommGroupScheme.baseChange b₁).obj T) ν U x
  calc _ = (x ≫ (CommGroupScheme.groupHom (cocharacterLattice.baseChange j₁ _ ν)).hom.hom).left ≫
          (CommGroupScheme.groupHom (towerIsoOf b₁ j₁ T b₂ hc₁).inv).hom.hom.left ≫
            pullback.fst T.X.hom b₂ := by
        simp only [cocharacterLattice.congr_apply, Iso.symm_hom, comp_groupHom_comp,
          Over.comp_left, Category.assoc]
    _ = ((x ≫ (CommGroupScheme.groupHom (cocharacterLattice.baseChange j₁ _ ν)).hom.hom).left ≫
          pullback.fst ((CommGroupScheme.baseChange b₁).obj T).X.hom j₁) ≫
            pullback.fst T.X.hom b₁ := by
        rw [towerIsoOf_inv_left_fst]
        exact (Category.assoc _ _ _).symm
    _ = _ := by rw [h1, Over.comp_left]

/-- **Transitivity of cocharacter extension.** For `S₃ → S₂ → S₁ → B`, extending a
cocharacter of `T_{S₁}` to `T_{S₂}` and then to `T_{S₃}` is extending it to `T_{S₃}`
directly. -/
theorem cocharacter_tower_tower (hj : j₂ ≫ j₁ = j₃)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange b₁).obj T)) :
    cocharacterLattice.congr (towerIsoOf b₂ j₂ T b₃ hc₂).symm
        (cocharacterLattice.baseChange j₂ _
          (cocharacterLattice.congr (towerIsoOf b₁ j₁ T b₂ hc₁).symm
            (cocharacterLattice.baseChange j₁ _ ν))) =
      cocharacterLattice.congr (towerIsoOf b₁ j₃ T b₃ hc₃).symm
        (cocharacterLattice.baseChange j₃ _ ν) := by
  subst hj
  apply cocharacterLattice.ext_points
  intro U x
  apply baseChangePoint_ext b₃ T.toGrp
  rw [towerCocharacter_points_left b₂ b₃ j₂ T hc₂, towerCocharacter_points_left b₁ b₂ j₁ T hc₁,
    towerCocharacter_points_left b₁ b₃ (j₂ ≫ j₁) T hc₃]
  let h : (Over.map j₁).obj ((Over.map j₂).obj U) ⟶ (Over.map (j₂ ≫ j₁)).obj U :=
    Over.homMk (𝟙 U.left) (by simp)
  have hgm : baseChangePointsEquiv j₁ (Gm S₁).toGrp ((Over.map j₂).obj U)
        (baseChangePointsEquiv j₂ (Gm S₂).toGrp U (x ≫ (Gm.baseChangeIso j₂).inv.hom.hom) ≫
          (Gm.baseChangeIso j₁).inv.hom.hom) =
      h ≫ baseChangePointsEquiv (j₂ ≫ j₁) (Gm S₁).toGrp U
        (x ≫ (Gm.baseChangeIso (j₂ ≫ j₁)).inv.hom.hom) := by
    apply (Gm.pointsEquiv S₁ _).injective
    rw [Gm.pointsEquiv_naturality, gm_baseChangePoint_points, gm_baseChangePoint_points,
      gm_baseChangePoint_points]
    change _ = Units.map (𝟙 U.left : U.left ⟶ U.left).appTop.hom.toMonoidHom _
    simp
  rw [hgm, Category.assoc, Over.comp_left]
  simp [h]

end Transitivity

end StarActionFiniteStage

end Langlands.GroupScheme
