import Langlands.Geometry.Building.TameDescent.WeilRestrictionAdjunction
import Langlands.Geometry.Building.TameDescent.WeilRestrictionSplitTorus
import Langlands.GroupScheme.Rational.RootSubgroupBaseChange

/-! # Character-orbit root groups under Weil evaluation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Pullback

variable {B B' : Scheme.{u}} (b : B' ⟶ B)

local notation "F" => Over.pullback b

private theorem pullback_line_coord {T : Over B} (x : T ⟶ AffineLine.scheme B) :
    AffineLine.homEquiv _ ((F).map x ≫ (AffineLine.baseChangeIso b).inv) =
      (pullback.fst T.hom b).appTop (AffineLine.homEquiv T x) := by
  have h : (AffineLine.baseChangeIso b).inv.left.appTop (AffineLine.coord B') =
      (pullback.fst (AffineLine.scheme B).hom b).appTop (AffineLine.coord B) := by
    rw [← AffineLine.baseChangeIso_appTop_coord b, ← CommRingCat.comp_apply,
      ← Scheme.Hom.comp_appTop, ← Category.assoc, ← Over.comp_left,
      Iso.inv_hom_id, Over.id_left, Category.id_comp]
    rfl
  have hfst : ((F).map x).left ≫ pullback.fst (AffineLine.scheme B).hom b =
      pullback.fst T.hom b ≫ x.left := by
    change pullback.lift (pullback.fst T.hom b ≫ x.left) (pullback.snd T.hom b) _ ≫
      pullback.fst (AffineLine.scheme B).hom b = pullback.fst T.hom b ≫ x.left
    exact pullback.lift_fst _ _ _
  rw [AffineLine.homEquiv_comp, AffineLine.homEquiv_apply, h]
  calc
    _ = (((F).map x).left ≫ pullback.fst (AffineLine.scheme B).hom b).appTop
        (AffineLine.coord B) := by rw [Scheme.Hom.comp_appTop]; rfl
    _ = _ := by rw [hfst, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]; rfl

variable {S : CommGroupScheme B} (a : characterLattice S)

local notation "S'" => Functor.obj (CommGroupScheme.baseChange b) S
local notation "a'" => characterLattice.baseChange b S a

private theorem pullback_character_line :
    (F).map ((CommGroupScheme.groupHom a).hom.hom ≫ AffineLine.unitInclusion B) ≫
        (AffineLine.baseChangeIso b).inv =
      (CommGroupScheme.groupHom a').hom.hom ≫ AffineLine.unitInclusion B' := by
  apply AffineLine.hom_ext
  rw [pullback_line_coord, AffineLine.homEquiv_comp_unitInclusion,
    AffineLine.homEquiv_comp_unitInclusion]
  have h := RelativeRoot.characterValue_baseChange b a (S').X (𝟙 _)
  rw [Category.id_comp] at h
  have hp : GroupScheme.baseChangePointsEquiv b S.toGrp (S').X (𝟙 _) =
      (Over.mapPullbackAdj b).counit.app S.X := by
    apply Over.OverMorphism.ext
    rw [GroupScheme.baseChangePointsEquiv_left, Over.id_left, Category.id_comp,
      Over.mapPullbackAdj_counit_app]
    rfl
  rw [hp, Gm.pointsEquiv_naturality] at h
  exact (congrArg Units.val h).symm

private def lineProductIso (T : Over B) :
    (F).obj (T ⊗ AffineLine.scheme B) ≅ (F).obj T ⊗ AffineLine.scheme B' :=
  prodComparisonIso F T _ ≪≫ whiskerLeftIso _ (AffineLine.baseChangeIso b).symm

@[reassoc] private theorem lineProductIso_hom_fst (T : Over B) :
    (lineProductIso b T).hom ≫ fst _ _ = (F).map (fst T (AffineLine.scheme B)) := by
  simp only [lineProductIso, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_fst, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst]

@[reassoc] private theorem lineProductIso_hom_snd (T : Over B) :
    (lineProductIso b T).hom ≫ snd _ _ =
      (F).map (snd T (AffineLine.scheme B)) ≫ (AffineLine.baseChangeIso b).inv := by
  simp only [lineProductIso, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc,
    whiskerLeft_snd, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd_assoc, Iso.symm_hom]

@[reassoc] private theorem lineProductIso_character (T : Over B) :
    (F).map (T ◁ ((CommGroupScheme.groupHom a).hom.hom ≫ AffineLine.unitInclusion B)) ≫
        (lineProductIso b T).hom =
      (prodComparisonIso F T S.X).hom ≫
        ((F).obj T ◁ ((CommGroupScheme.groupHom a').hom.hom ≫ AffineLine.unitInclusion B')) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, lineProductIso_hom_fst, ← CategoryTheory.Functor.map_comp, whiskerLeft_fst,
      prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_fst]
  · rw [Category.assoc, lineProductIso_hom_snd, ← CategoryTheory.Functor.map_comp_assoc, whiskerLeft_snd,
      CategoryTheory.Functor.map_comp, Category.assoc, pullback_character_line, Category.assoc,
      whiskerLeft_snd, prodComparisonIso_hom, CartesianMonoidalCategory.prodComparison_snd_assoc]

@[reassoc] private theorem lineProductIso_zero (T : Over B) :
    (F).map (lift (𝟙 T) (toUnit T ≫ AffineLine.zeroSection B)) ≫ (lineProductIso b T).hom =
      lift (𝟙 ((F).obj T)) (toUnit _ ≫ AffineLine.zeroSection B') := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lineProductIso_hom_fst, ← CategoryTheory.Functor.map_comp, lift_fst, lift_fst,
      (F).map_id]
  · apply AffineLine.hom_ext
    rw [Category.assoc, lineProductIso_hom_snd, ← CategoryTheory.Functor.map_comp_assoc, lift_snd, lift_snd,
      pullback_line_coord, AffineLine.homEquiv_comp_zeroSection,
      AffineLine.homEquiv_comp_zeroSection, map_zero]

end Pullback

section Evaluation

variable {B B' : Scheme.{u}} (b : B' ⟶ B) {H : GroupScheme B} {G : GroupScheme B'}
  (ev : (GroupScheme.baseChange b).obj H ⟶ G)
  (E : ∀ T : Over B, (T ⟶ H.X) ≃* ((Over.pullback b).obj T ⟶ G.X))
  (hE : ∀ (T : Over B) (x : T ⟶ H.X), E T x = (Over.pullback b).map x ≫ ev.hom.hom)
  {S : CommGroupScheme B} (i : S.toGrp ⟶ H) (a : characterLattice S)

local notation "F" => Over.pullback b
local notation "S'" => Functor.obj (CommGroupScheme.baseChange b) S
local notation "i'" => CategoryTheory.Functor.map (GroupScheme.baseChange b) i ≫ ev
local notation "a'" => characterLattice.baseChange b S a

include hE

private theorem evaluation_naturality {T U : Over B} (f : T ⟶ U) (x : U ⟶ H.X) :
    E T (f ≫ x) = (F).map f ≫ E U x := by
  simp only [hE, CategoryTheory.Functor.map_comp, Category.assoc]

private theorem evaluation_orbit {T : Over B} (x : T ⟶ H.X) :
    E (T ⊗ S.X) (RelativeRoot.orbit i x) =
      (prodComparisonIso F T S.X).hom ≫
        RelativeRoot.orbit (S := S') (G := G) i' (E T x) := by
  have ht : E (T ⊗ S.X) (snd T S.X ≫ i.hom.hom) =
      (prodComparisonIso F T S.X).hom ≫ snd ((F).obj T) (S').X ≫ (i').hom.hom := by
    rw [hE]
    change (F).map (snd T S.X ≫ i.hom.hom) ≫ ev.hom.hom =
      (prodComparisonIso F T S.X).hom ≫ snd ((F).obj T) ((F).obj S.X) ≫
        ((F).map i.hom.hom ≫ ev.hom.hom)
    rw [CategoryTheory.Functor.map_comp, Category.assoc, prodComparisonIso_hom,
      CartesianMonoidalCategory.prodComparison_snd_assoc]
  have hx : E (T ⊗ S.X) (fst T S.X ≫ x) =
      (prodComparisonIso F T S.X).hom ≫ fst ((F).obj T) (S').X ≫ E T x := by
    rw [evaluation_naturality b ev E hE]
    exact (CartesianMonoidalCategory.prodComparison_fst_assoc F T S.X (E T x)).symm
  simp only [RelativeRoot.orbit, AutomorphicAction.conjugation_act, map_mul, map_inv, ht, hx,
    MonObj.comp_mul, GrpObj.comp_inv]

private theorem orbitExtension_iff {T : Over B} (x : T ⟶ H.X)
    (c : T ⊗ AffineLine.scheme B ⟶ H.X) :
    RelativeRoot.IsOrbitExtension i a x c ↔
      RelativeRoot.IsOrbitExtension (S := S') (G := G) i' a' (E T x)
        ((lineProductIso b T).inv ≫ E (T ⊗ AffineLine.scheme B) c) := by
  rw [RelativeRoot.IsOrbitExtension, RelativeRoot.IsOrbitExtension,
    ← (E (T ⊗ S.X)).injective.eq_iff, evaluation_naturality b ev E hE,
    evaluation_orbit b ev E hE]
  have h := lineProductIso_character_assoc b a T (lineProductIso b T).inv
  rw [Iso.hom_inv_id, Category.comp_id] at h
  rw [h, Category.assoc, Category.assoc, cancel_epi]

private theorem evaluation_evalZero {T : Over B} (c : T ⊗ AffineLine.scheme B ⟶ H.X) :
    E T (Dynamic.evalZero c) =
      Dynamic.evalZero ((lineProductIso b T).inv ≫ E (T ⊗ AffineLine.scheme B) c) := by
  rw [Dynamic.evalZero, Dynamic.evalZero, evaluation_naturality b ev E hE,
    ← lineProductIso_zero, Category.assoc, Iso.hom_inv_id_assoc]

private theorem evaluation_mem_relativeRoot_iff {T : Over B} (x : T ⟶ H.X) :
    E T x ∈ (RelativeRoot.subgroup (S := S') (G := G) i' a').carrier ((F).obj T) ↔
      x ∈ (RelativeRoot.subgroup i a).carrier T := by
  rw [RelativeRoot.mem_subgroup, RelativeRoot.mem_subgroup]
  constructor
  · rintro ⟨c, hc, h0⟩
    let d := (E (T ⊗ AffineLine.scheme B)).symm ((lineProductIso b T).hom ≫ c)
    have hd : (lineProductIso b T).inv ≫ E (T ⊗ AffineLine.scheme B) d = c := by
      dsimp only [d]
      rw [MulEquiv.apply_symm_apply, Iso.inv_hom_id_assoc]
    refine ⟨d, (orbitExtension_iff b ev E hE i a x d).mpr (hd.symm ▸ hc), ?_⟩
    apply (E T).injective
    rw [evaluation_evalZero b ev E hE, hd, h0, map_one]
  · rintro ⟨c, hc, h0⟩
    refine ⟨_, (orbitExtension_iff b ev E hE i a x c).mp hc, ?_⟩
    rw [← evaluation_evalZero b ev E hE, h0, map_one]

end Evaluation

variable (k l : Type u) [Field k] [Field l] [Algebra k l] [FiniteDimensional k l]
  (G : GroupScheme (Spec (CommRingCat.of l))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]

local notation "Rk" => CommRingCat.of k
local notation "b" => baseMap k l
local notation "H" => weilRestriction k l G
local notation "F" => Over.pullback b
local notation "E" => weilTestPointsEquiv k l G

/-- Relative root-group membership corresponds on every pulled-back test scheme. -/
theorem weilTestPointsEquiv_mem_relativeRoot_iff {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ H) (a : characterLattice S) {T : Over (Spec Rk)} (x : T ⟶ (H).X) :
    E T x ∈ (RelativeRoot.subgroup (S := (CommGroupScheme.baseChange b).obj S) (G := G)
      (weilEvaluatedTorus k l G i) (characterLattice.baseChange b S a)).carrier ((F).obj T) ↔
      x ∈ (RelativeRoot.subgroup (S := S) (G := H) i a).carrier T := by
  exact evaluation_mem_relativeRoot_iff b (weilEvaluation k l G) E
    (weilTestPointsEquiv_apply k l G) i a x

/-- Weil evaluation on rational points matches the actual relative root groups. -/
theorem mem_rootGroupPoints_weilEvaluatedTorus_iff {S : CommGroupScheme (Spec Rk)}
    (i : S.toGrp ⟶ H) (a : characterLattice S) (g : rationalPoints H) :
    weilRationalPointsEquiv k l G g ∈ rootGroupPoints
      (S := (CommGroupScheme.baseChange b).obj S) (G := G)
      (weilEvaluatedTorus k l G i) (characterLattice.baseChange b S a) ↔
      g ∈ rootGroupPoints (S := S) (G := H) i a := by
  let P := RelativeRoot.subgroup (S := (CommGroupScheme.baseChange b).obj S) (G := G)
    (weilEvaluatedTorus k l G i) (characterLattice.baseChange b S a)
  let q := preservesTerminalIso F
  have hr := weilTestPointsEquiv_rational k l G g
  refine Iff.trans ?_ (weilTestPointsEquiv_mem_relativeRoot_iff k l G i a g)
  change weilRationalPointsEquiv k l G g ∈ P.carrier (𝟙_ _) ↔ E (𝟙_ _) g ∈ P.carrier _
  rw [← hr]
  constructor
  · intro hg
    have h := P.comp_mem q.hom hg
    simpa only [q, ← Category.assoc, Iso.hom_inv_id, Category.id_comp] using h
  · exact P.comp_mem q.inv

end Langlands.Geometry.Building
