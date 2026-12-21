import Langlands.Ngo.Hitchin.FixedNorm
import Langlands.Ngo.Hitchin.DeckNorm

/-! # The simultaneous action on a power of a restricted multiplicative group -/

noncomputable section
universe u v w d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K : CommGroupScheme Y}
  {G : Type v} [Group G] {I : Type w} [Fintype I] {N : Type d} [AddCommGroup N]

namespace PowerCoordinates
variable (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N)

theorem column_basis (i : I) : D.column b (b i) = D.single i := by
  classical
  apply D.proj_ext
  intro j
  rw [D.column_proj, b.repr_self, Finsupp.single_apply]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, one_zsmul, D.diag]
  · rw [ite_eq_right h, zero_zsmul, D.offDiag i j h]

theorem column_matrix (L : N →ₗ[ℤ] N) (e : J ⟶ J) (n : N) :
    D.column b n ≫ D.matrix b L e = e ≫ D.column b (L n) := by
  apply D.proj_ext
  intro i
  rw [Category.assoc e, D.column_proj, Preadditive.comp_zsmul, Category.comp_id]
  have h : b.repr (L n) i = ∑ j, b.repr n j * b.repr (L (b j)) i := by
    conv_lhs => rw [← b.sum_repr n]
    simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
      zsmul_eq_mul, Int.cast_id]
  rw [h, Finset.sum_smul, column, Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Preadditive.zsmul_comp, matrix, D.single_assemble, Preadditive.zsmul_comp,
    Category.assoc, D.column_proj, Preadditive.comp_zsmul, Category.comp_id, mul_smul]

/-- The tensor product action written in integral coordinates. -/
def matrixAction (ρ : Representation ℤ G N) (e : G →* CategoryTheory.End J) :
    G →* CategoryTheory.End K where
  toFun g := .of (D.matrix b (ρ g) (e g).asHom)
  map_one' := by
    apply End.ext
    apply D.single_ext
    intro i
    change D.single i ≫ D.matrix b (ρ 1) (e 1).asHom = D.single i ≫ 𝟙 K
    rw [matrix, D.single_assemble, map_one, map_one, End.one_asHom, Module.End.one_apply,
      D.column_basis, Category.id_comp, Category.comp_id]
  map_mul' g h := by
    apply End.ext
    apply D.single_ext
    intro i
    change D.single i ≫ D.matrix b (ρ (g * h)) (e (g * h)).asHom =
      D.single i ≫ D.matrix b (ρ h) (e h).asHom ≫ D.matrix b (ρ g) (e g).asHom
    rw [← Category.assoc, ← D.column_basis b i, D.column_matrix, D.column_matrix,
      Category.assoc, D.column_matrix, map_mul, map_mul, End.mul_asHom,
      Module.End.mul_apply, Category.assoc]

end PowerCoordinates

namespace UnitRestriction
open MarkedModification WeilRestrictionBaseChange
variable (E : UnitRestriction p J) (i : Z ⟶ Z) (hi : i ≫ p = p)

/-- Translation of the cover factor of the pulled back test. -/
def deckTest (T : Over Y) : ((Over.pullback p).obj T).left ⟶ ((Over.pullback p).obj T).left :=
  pullback.lift (pullback.fst T.hom p) (pullback.snd T.hom p ≫ i)
    (by rw [Category.assoc, hi, pullback.condition])

@[reassoc] theorem deckTest_fst (T : Over Y) :
    deckTest i hi T ≫ pullback.fst T.hom p = pullback.fst T.hom p := pullback.lift_fst _ _ _

@[reassoc] theorem deckTest_snd (T : Over Y) :
    deckTest i hi T ≫ pullback.snd T.hom p = pullback.snd T.hom p ≫ i := pullback.lift_snd _ _ _

variable [IsIso i]

theorem deckMap_points (T : Over Y) (x : T ⟶ J.X) :
    E.points T (x ≫ (CommGroupScheme.groupHom (E.deckMap i hi)).hom.hom) =
      Units.map (deckTest i hi T).appTop.hom.toMonoidHom (E.points T x) := by
  let h : IsPullback i p p (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [hi, Category.comp_id]⟩
  let y := x ≫ (baseChangeIdIso J.toGrp).inv.hom.hom
  let u : (Over.map (𝟙 Y)).obj T ⟶ T := (Over.mapId Y).hom.app T
  have he : baseChangePointsEquiv (𝟙 Y) J.toGrp T y = u ≫ x := by
    rw [← CategoryTheory.Iso.hom_inv_id_assoc ((Over.mapId Y).app T)
      (baseChangePointsEquiv (𝟙 Y) J.toGrp T y)]
    change u ≫ ((Over.mapId Y).inv.app T ≫ _) = _
    rw [baseChangePointsEquiv_id]
    unfold y
    rw [Category.assoc x, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have ht : (testIso h T).hom.left ≫ ((Over.pullback p).map u).left = deckTest i hi T := by
    apply pullback.hom_ext
    · rw [Category.assoc, (RelativeIdentityComponent.overPullback_isPullback p u).w,
        deckTest_fst]
      change (testIso h T).hom.left ≫ pullback.fst (T.hom ≫ 𝟙 _) p ≫ 𝟙 _ = _
      rw [Category.comp_id, testIso_hom_fst]
    · rw [Category.assoc, show ((Over.pullback p).map u).left ≫ pullback.snd T.hom p =
        pullback.snd (T.hom ≫ 𝟙 _) p from Over.w ((Over.pullback p).map u),
        testIso_hom_snd, deckTest_snd]
  change E.points T (x ≫ (baseChangeIdIso J.toGrp).inv.hom.hom ≫
    ((E.baseChange h).unitsIso E).hom.hom.hom) = _
  rw [← Category.assoc]
  refine ((E.baseChange h).unitsIso_points E T y).trans ?_
  change Units.map (testIso h T).hom.left.appTop.hom.toMonoidHom
    (E.points _ (baseChangePointsEquiv (𝟙 Y) J.toGrp T y)) = _
  rw [he, E.natural, ← ht]
  rfl


omit [IsIso i] in
theorem deckTest_comp (j : Z ⟶ Z) (hj : j ≫ p = p) (T : Over Y) :
    deckTest i hi T ≫ deckTest j hj T =
      deckTest (i ≫ j) (p := p) (by rw [Category.assoc, hj, hi]) T := by
  apply pullback.hom_ext
  · rw [Category.assoc, deckTest_fst, deckTest_fst, deckTest_fst]
  · rw [Category.assoc, deckTest_snd, deckTest_snd_assoc, deckTest_snd]

theorem deckMap_comp (j : Z ⟶ Z) [IsIso j] (hj : j ≫ p = p) :
    E.deckMap j hj ≫ E.deckMap i hi =
      E.deckMap (i ≫ j) (by rw [Category.assoc, hj, hi]) := by
  apply CommGroupScheme.hom_ext_points
  intro T x
  apply (E.points T).injective
  rw [comp_groupHom_comp, E.deckMap_points, E.deckMap_points, E.deckMap_points,
    ← deckTest_comp i hi j hj]
  rfl

theorem deckMap_id : E.deckMap (𝟙 Z) (Category.id_comp _) = 𝟙 J := by
  apply CommGroupScheme.hom_ext_points
  intro T x
  have ht : deckTest (𝟙 Z) (Category.id_comp p) T = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [deckTest_fst, Category.id_comp]
    · rw [deckTest_snd, Category.id_comp, Category.comp_id]
  apply (E.points T).injective
  rw [E.deckMap_points, ht, show (CommGroupScheme.groupHom (𝟙 J)).hom.hom = 𝟙 _ from rfl,
    Category.comp_id]
  ext
  simp

variable (σ : G →* Aut (Over.mk p))

local instance deck_isIso (g : G) : IsIso (σ g).asIso.hom.left :=
  inferInstanceAs (IsIso (((Over.forget _).mapIso (σ g).asIso).hom))

/-- Inverse pullback is a left action on the group of restricted units. -/
def deckAction : G →* CategoryTheory.End J where
  toFun g := .of (E.deckMap (σ g⁻¹).asIso.hom.left (Over.w _))
  map_one' := by
    apply End.ext
    simp only [inv_one, map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left, End.one_asHom]
    exact E.deckMap_id
  map_mul' g h := by
    apply End.ext
    simp only [mul_inv_rev, map_mul, Aut.mul_asIso, Iso.trans_hom, Over.comp_left, End.mul_asHom]
    exact (E.deckMap_comp _ (Over.w _) _ (Over.w _)).symm

/-- The simultaneous action of the deck group on units and on cocharacters. -/
def inducedAction (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N)
    (ρ : Representation ℤ G N) : G →* CategoryTheory.End K :=
  D.matrixAction b ρ (E.deckAction σ)

theorem sheetValue_deck {V : Over Y} {l : V.left ⟶ Z} (hl : l ≫ p = V.hom)
    (g : G) (x : V ⟶ J.X) :
    E.sheetValue (sheet hl) (x ≫ (CommGroupScheme.groupHom (E.deckAction σ g).asHom).hom.hom) =
    E.sheetValue (deckSheet σ hl g) x := by
  have he : sheet hl ≫ deckTest (p := p) (σ g⁻¹).asIso.hom.left (Over.w _) V = deckSheet σ hl g := by
    apply pullback.hom_ext
    · rw [Category.assoc, deckTest_fst, sheet_fst, deckSheet_fst]
    · rw [Category.assoc, deckTest_snd, sheet_snd_assoc, deckSheet_snd]
  simp only [sheetValue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  dsimp only [deckAction, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [E.deckMap_points, ← he]
  rfl

end UnitRestriction
end Langlands.Ngo.Hitchin
