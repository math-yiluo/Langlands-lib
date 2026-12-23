import Langlands.GroupScheme.Reductive.RadicalFieldExtension.RationalSide
import Langlands.GroupScheme.OrbitMapFlatProof
import Langlands.GroupScheme.PointCentralizer
import Langlands.AlgebraicGeometry.SeparableReducedBaseChange

/-! # Flat local conjugators on a reduced closed geometric orbit -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.ConjugacyRelation

open GroupScheme

section AlgebraicallyClosed

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [QuasiCompact G.X.hom]
  {O : Over (Spec (CommRingCat.of k))} [IsReduced O.left]
  (j : O ⟶ G.X) [IsClosedImmersion j.left] (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X)
  (h : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X,
    (∃ t, t ≫ j = y) ↔ IsConj x y)

include h in
/-- The geometric orbit map factors through the prescribed closed subscheme
and induces a faithfully flat quasi-compact morphism onto it. -/
theorem exists_flat_projection :
    ∃ p : G.X ⟶ O, Surjective p.left ∧ Flat p.left ∧ QuasiCompact p.left ∧
      p ≫ j = 𝟙 G.X * (toUnit G.X ≫ x) * (𝟙 G.X)⁻¹ := by
  have : Mono j := Over.mono_of_mono_left j
  have : LocallyOfFiniteType O.hom := by rw [← j.w]; infer_instance
  have : IsLocallyNoetherian O.left := LocallyOfFiniteType.isLocallyNoetherian O.hom
  have : Smooth (snd G.X O).left := inferInstanceAs (Smooth (pullback.snd G.X.hom O.hom))
  have : GeometricallyReduced (snd G.X O).left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth _
  have : IsReduced (G.X ⊗ O).left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian (snd G.X O).left
  have : LocallyOfFiniteType (G.X ⊗ O).hom := by rw [← (snd G.X O).w]; infer_instance
  let r := fst G.X O * (snd G.X O ≫ j) * (fst G.X O)⁻¹
  have hr : ∀ t : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X ⊗ O,
      (t ≫ r).left (IsLocalRing.closedPoint k) ∈ Set.range j.left := by
    intro t
    have hc : IsConj x (t ≫ r) := by
      refine ((h _).mp ⟨t ≫ snd _ _, rfl⟩).trans (isConj_iff.mpr ⟨t ≫ fst _ _, ?_⟩)
      simp only [r, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc]
    obtain ⟨s, hs⟩ := (h _).mpr hc
    rw [← hs]
    exact ⟨s.left _, rfl⟩
  obtain ⟨a, ha⟩ := RadicalFieldExtension.exists_lift_of_rationalPoints j r hr
  have he {Y : Over (Spec (CommRingCat.of k))} (g : Y ⟶ G.X) (y : Y ⟶ O) :
      (lift g y ≫ a) ≫ j = g * (y ≫ j) * g⁻¹ := by
    rw [Category.assoc, ha]
    simp only [r, MonObj.comp_mul, GrpObj.comp_inv, lift_fst, lift_snd_assoc]
  let act : SchemeAction G O := schemeActionOfPointLaws a
    (fun y => by apply (cancel_mono j).mp; rw [he, one_mul, inv_one, mul_one])
    (fun g g' y => by apply (cancel_mono j).mp; rw [he, he, he]; group)
  have ha' {Y : Over (Spec (CommRingCat.of k))} (g : Y ⟶ G.X) (y : Y ⟶ O) :
      act.act g y ≫ j = g * (y ≫ j) * g⁻¹ := he g y
  obtain ⟨t, ht⟩ := (h x).mpr (IsConj.refl x)
  have htrans : ∀ y : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ O,
      ∃ g : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ G.X, act.act g t = y := by
    intro y
    obtain ⟨g, hg⟩ := isConj_iff.mp ((h (y ≫ j)).mp ⟨y, rfl⟩)
    exact ⟨g, (cancel_mono j).mp (by rw [ha', ht, hg])⟩
  obtain ⟨hf, hs, hq⟩ := orbitMapFaithfullyFlat k G O act t htrans
  exact ⟨_, hs, hf, hq, by rw [ha', Category.assoc, ht]⟩

end AlgebraicallyClosed
section BaseChange

variable {S S' : Scheme.{u}} {G : GroupScheme S} {O : Over S} (i : O ⟶ G.X)
  {b : S' ⟶ S} (x : Over.mk b ⟶ G.X)

/-- Reading membership on the base change via the group of points over the extension. -/
theorem geometric_points
    (h : ∀ y : Over.mk b ⟶ G.X, (∃ t, t ≫ i = y) ↔ IsConj x y)
    (y : 𝟙_ (Over S') ⟶ ((GroupScheme.baseChange b).obj G).X) :
    (∃ t, t ≫ (Over.pullback b).map i = y) ↔ IsConj (baseChangeBasePointsEquiv b G |>.symm x) y := by
  let e := baseChangeBasePointsEquiv b G
  have hm (t : 𝟙_ (Over S') ⟶ (Over.pullback b).obj O) :
      (e (t ≫ (Over.pullback b).map i)).left = t.left ≫ pullback.fst O.hom b ≫ i.left := by
    rw [baseChangeBasePointsEquiv_left]
    change (t.left ≫ ((Over.pullback b).map i).left) ≫ pullback.fst G.X.hom b = _
    have hw : (pullback.fst O.hom b ≫ i.left) ≫ G.X.hom = pullback.snd O.hom b ≫ b := by
      rw [Category.assoc, i.w, pullback.condition]
    rw [Category.assoc]
    exact congrArg (t.left ≫ ·) (pullback.lift_fst _ _ hw)
  constructor
  · rintro ⟨t, rfl⟩
    have ht : (t.left ≫ pullback.fst O.hom b) ≫ O.hom = b := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, show t.left ≫ pullback.snd O.hom b = 𝟙 _ from t.w,
        Category.id_comp]
    have hc := (h (e (t ≫ (Over.pullback b).map i))).mp
      ⟨Over.homMk (t.left ≫ pullback.fst O.hom b) ht,
        Over.OverMorphism.ext (by rw [hm]; exact Category.assoc _ _ _)⟩
    have hc' : IsConj (e.symm x) (e.symm (e (t ≫ (Over.pullback b).map i))) :=
      e.symm.toMonoidHom.map_isConj hc
    rw [e.symm_apply_apply] at hc'
    exact hc'
  · intro hc
    have hc' : IsConj (e (e.symm x)) (e y) := e.toMonoidHom.map_isConj hc
    rw [e.apply_symm_apply] at hc'
    obtain ⟨t, ht⟩ := (h _).mpr hc'
    have ht' : t.left ≫ O.hom = 𝟙 S' ≫ b := by simp
    refine ⟨Over.homMk (pullback.lift t.left (𝟙 S') ht')
      (by exact pullback.lift_snd _ _ _), e.injective ?_⟩
    apply Over.OverMorphism.ext
    rw [hm, ← ht]
    exact pullback.lift_fst_assoc _ _ ht' _

variable (p : ((GroupScheme.baseChange b).obj G).X ⟶ (Over.pullback b).obj O)
  (hp : p ≫ (Over.pullback b).map i = 𝟙 _ *
    (toUnit _ ≫ (baseChangeBasePointsEquiv b G).symm x) * (𝟙 _)⁻¹)

include hp in
/-- Formula for the geometric projection on tests, in the original group. -/
theorem projection_on_tests (T : Over S') (c : T ⟶ ((GroupScheme.baseChange b).obj G).X) :
    ((Over.mapPullbackAdj b).homEquiv T O).symm (c ≫ p) ≫ i =
      baseChangePointsEquiv b G T c *
      (Over.homMk (U := (Over.map b).obj T) (V := Over.mk b) T.hom (by simp) ≫ x) *
      (baseChangePointsEquiv b G T c)⁻¹ := by
  have h : ((Over.mapPullbackAdj b).homEquiv T O).symm (c ≫ p) ≫ i =
      baseChangePointsEquiv b G T ((c ≫ p) ≫ (Over.pullback b).map i) :=
    (Adjunction.homEquiv_naturality_right_symm _ _ _).symm
  rw [h, Category.assoc, hp, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv,
    Category.comp_id, ← Category.assoc, comp_toUnit, map_mul, map_mul, map_inv,
    baseChangePointsEquiv_toUnit_comp_symm]

include hp in
/-- A point of the orbit over an extension test admits an fpqc local conjugator. -/
theorem exists_local_conjugator [Surjective p.left] [Flat p.left] [QuasiCompact p.left]
    (W : Over S) (u : W ⟶ Over.mk b) (y : W ⟶ O) :
    ∃ (Z : Over S) (f : Z ⟶ W) (k : Z ⟶ G.X),
      Surjective f.left ∧ Flat f.left ∧ QuasiCompact f.left ∧
      f ≫ y ≫ i = k * (f ≫ u ≫ x) * k⁻¹ := by
  let T := Over.mk u.left
  let m : (Over.map b).obj T ⟶ W := Over.homMk (𝟙 _) (by simp [T]; exact u.w.symm)
  let y' := (Over.mapPullbackAdj b).homEquiv T O (m ≫ y)
  let R := pullback y' p
  let f := pullback.fst y' p
  let c := pullback.snd y' p
  have sq := (IsPullback.of_hasPullback y' p).map (Over.forget S')
  simp only [Over.forget_map] at sq
  change IsPullback f.left c.left y'.left p.left at sq
  refine ⟨(Over.map b).obj R, (Over.map b).map f ≫ m, baseChangePointsEquiv b G R c, ?_, ?_, ?_, ?_⟩
  · change Surjective (f.left ≫ 𝟙 _)
    rw [Category.comp_id]
    exact MorphismProperty.of_isPullback (P := @Surjective) sq.flip inferInstance
  · change Flat (f.left ≫ 𝟙 _)
    rw [Category.comp_id]
    exact MorphismProperty.of_isPullback (P := @Flat) sq.flip inferInstance
  · change QuasiCompact (f.left ≫ 𝟙 _)
    rw [Category.comp_id]
    exact MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  · have hu : ((Over.map b).map f ≫ m) ≫ u =
        Over.homMk (U := (Over.map b).obj R) (V := Over.mk b) R.hom (by simp) := by
      apply Over.OverMorphism.ext
      change (f.left ≫ 𝟙 _) ≫ u.left = R.hom
      rw [Category.comp_id]
      exact f.w
    have hy : ((Over.mapPullbackAdj b).homEquiv R O).symm (c ≫ p) =
        ((Over.map b).map f ≫ m) ≫ y := by
      rw [show c ≫ p = f ≫ y' from pullback.condition.symm,
        Adjunction.homEquiv_naturality_left_symm, Category.assoc]
      exact congrArg ((Over.map b).map f ≫ ·) (Equiv.symm_apply_apply _ _)
    rw [← Category.assoc, ← hy, projection_on_tests i x p hp, ← hu, Category.assoc]

include hp in
/-- Conversely any conjugate over an extension test already factors through the orbit. -/
theorem factors_of_conjugate {W : Over S} (u : W ⟶ Over.mk b) (y : W ⟶ G.X)
    (hy : IsConj (u ≫ x) y) : ∃ t : W ⟶ O, t ≫ i = y := by
  obtain ⟨k, rfl⟩ := isConj_iff.mp hy
  let T := Over.mk u.left
  let m : (Over.map b).obj T ≅ W := Over.isoMk (Iso.refl _) (by simp [T]; exact u.w.symm)
  let c := (baseChangePointsEquiv b G T).symm (m.hom ≫ k)
  refine ⟨m.inv ≫ ((Over.mapPullbackAdj b).homEquiv T O).symm (c ≫ p), ?_⟩
  have hu : m.hom ≫ u = Over.homMk (U := (Over.map b).obj T) (V := Over.mk b) T.hom (by simp) := by
    apply Over.OverMorphism.ext
    exact Category.id_comp _
  rw [Category.assoc, projection_on_tests i x p hp, ← hu,
    show baseChangePointsEquiv b G T c = m.hom ≫ k from MulEquiv.apply_symm_apply _ _]
  simp only [MonObj.comp_mul, GrpObj.comp_inv, Category.assoc, Iso.inv_hom_id_assoc]

end BaseChange

section Field

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
  [Algebra.IsSeparable F K] [IsAlgClosed K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [Smooth G.X.hom] [QuasiCompact G.X.hom]
  {O : Over (Spec (CommRingCat.of F))} [IsReduced O.left]
  (i : O ⟶ G.X) [IsClosedImmersion i.left]

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap F K))

/-- Geometric points determine the flat orbit presentation after separable algebraic closure. -/
theorem exists_geometric_projection (x : Over.mk b ⟶ G.X)
    (h : ∀ y : Over.mk b ⟶ G.X, (∃ t, t ≫ i = y) ↔ IsConj x y) :
    ∃ p : ((GroupScheme.baseChange b).obj G).X ⟶ (Over.pullback b).obj O,
      Surjective p.left ∧ Flat p.left ∧ QuasiCompact p.left ∧
      p ≫ (Over.pullback b).map i = 𝟙 _ *
        (toUnit _ ≫ (baseChangeBasePointsEquiv b G).symm x) * (𝟙 _)⁻¹ := by
  have : LocallyOfFiniteType O.hom := by rw [← i.w]; infer_instance
  have : IsLocallyNoetherian O.left := LocallyOfFiniteType.isLocallyNoetherian O.hom
  have : IsReduced ((Over.pullback b).obj O).left :=
    Langlands.AlgebraicGeometry.SeparableReducedBaseChange.isReduced_pullback F K O.hom
  have : IsClosedImmersion ((Over.pullback b).map i).left :=
    MorphismProperty.overPullbackMap (P := @IsClosedImmersion) b i inferInstance
  have : Smooth ((GroupScheme.baseChange b).obj G).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom b))
  have : QuasiCompact ((GroupScheme.baseChange b).obj G).X.hom :=
    inferInstanceAs (QuasiCompact (pullback.snd G.X.hom b))
  exact exists_flat_projection (G := (GroupScheme.baseChange b).obj G) ((Over.pullback b).map i)
    ((baseChangeBasePointsEquiv b G).symm x) (geometric_points i x h)

end Field

end Langlands.Stabilization.Elliptic.ConjugacyRelation
