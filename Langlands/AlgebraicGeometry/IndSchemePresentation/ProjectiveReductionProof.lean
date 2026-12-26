import Langlands.AlgebraicGeometry.IndSchemePresentation.ProjectiveReduction
import Langlands.AlgebraicGeometry.ReducedSubscheme
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Langlands.AlgebraicGeometry.IndSchemePresentation.Dimension
import Batteries.Tactic.OpenPrivate

/-! # Closed projective truncations in a scheme reduction -/

universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.ReducedSubscheme

namespace Langlands.IndSchemePresentation
namespace ProjectiveReduction

variable {k : CommRingCat.{u}} {F : CommAlgCat.{u} k ⥤ Type v}
    {M : IndSchemePresentation F} (R : M.Reduction)

open private Langlands.IndSchemePresentation.affineTest from
  Langlands.AlgebraicGeometry.IndSchemePresentation.Dimension

private theorem affine_ext {X Y : Over (Spec k)} {x y : X ⟶ Y}
    (h : ∀ (A : CommAlgCat.{u} k) (z : (algSpec k).obj (op A) ⟶ X), z ≫ x = z ≫ y) :
    x = y := by
  apply Over.OverMorphism.ext
  apply X.left.affineCover.hom_ext
  intro i
  let U := Over.mk (X.left.affineCover.f i ≫ X.hom)
  let a : U ⟶ X := Over.homMk (X.left.affineCover.f i)
  have : IsAffine U.left := inferInstanceAs (IsAffine (X.left.affineCover.X i))
  obtain ⟨A, ⟨e⟩⟩ := Langlands.IndSchemePresentation.affineTest U
  have he : a ≫ x = a ≫ y := by
    apply (cancel_epi e.inv).mp
    rw [← Category.assoc, ← Category.assoc, h]
  exact congrArg CommaMorphism.left he

private theorem promote (M : IndSchemePresentation F) {A : CommAlgCat.{u} k} {n m : ℕ}
    (h : n ≤ m) (x : (algSpec k).obj (op A) ⟶ M.X n) :
    ∃ y, M.points m A y = M.points n A x := by
  induction h with
  | refl => exact ⟨x, rfl⟩
  | step _ ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨_, (M.compatible _ A y).trans hy⟩


private def Agrees {V : Over (Spec k)} {n : ℕ} (x : V ⟶ R.X) (a : V ⟶ M.X n) : Prop :=
  ∀ (A : CommAlgCat.{u} k) (z : (algSpec k).obj (op A) ⟶ V),
    R.points A (z ≫ x) = M.points n A (z ≫ a)

private theorem agrees_of_affine {V : Over (Spec k)} {n : ℕ} {x : V ⟶ R.X} {a : V ⟶ M.X n}
    {A : CommAlgCat.{u} k} (e : V ≅ (algSpec k).obj (op A))
    (h : R.points A (e.inv ≫ x) = M.points n A (e.inv ≫ a)) : Agrees R x a := by
  intro B z
  obtain ⟨f, hf⟩ := (algSpec k).map_surjective (z ≫ e.hom)
  have he := congrArg (F.map f.unop) h
  rw [R.natural, M.natural, Quiver.Hom.op_unop, hf, Category.assoc, Category.assoc,
    e.hom_inv_id_assoc, e.hom_inv_id_assoc] at he
  exact he

private theorem agree_iff {V W T : Over (Spec k)} {n : ℕ} {x : V ⟶ R.X} {a : V ⟶ M.X n}
    {y : W ⟶ R.X} {b : W ⟶ M.X n} (hx : Agrees R x a) (hy : Agrees R y b)
    (i : T ⟶ V) (j : T ⟶ W) : i ≫ x = j ≫ y ↔ i ≫ a = j ≫ b := by
  constructor
  · intro h
    apply affine_ext
    intro A z
    apply M.injective n A
    rw [← Category.assoc, ← Category.assoc, ← hx, ← hy, Category.assoc, Category.assoc, h]
  · intro h
    apply affine_ext
    intro A z
    apply R.injective A
    rw [← Category.assoc, ← Category.assoc, hx, hy, Category.assoc, Category.assoc, h]

private theorem commonStage {V : Over (Spec k)} [IsAffine V.left] (x y : V ⟶ R.X) :
    ∃ (n : ℕ) (a b : V ⟶ M.X n), Agrees R x a ∧ Agrees R y b := by
  obtain ⟨A, ⟨e⟩⟩ := Langlands.IndSchemePresentation.affineTest V
  obtain ⟨n, a, ha⟩ := M.exhaustive A (R.points A (e.inv ≫ x))
  obtain ⟨m, b, hb⟩ := M.exhaustive A (R.points A (e.inv ≫ y))
  obtain ⟨a', ha'⟩ := promote M (le_max_left n m) a
  obtain ⟨b', hb'⟩ := promote M (le_max_right n m) b
  refine ⟨max n m, e.hom ≫ a', e.hom ≫ b', agrees_of_affine R e ?_, agrees_of_affine R e ?_⟩
  · rw [e.inv_hom_id_assoc, ha', ha]
  · rw [e.inv_hom_id_assoc, hb', hb]

private theorem separated [QuasiSeparated R.X.hom] (hp : M.Projective) :
    IsSeparated R.X.hom := by
  apply IsSeparated.of_valuativeCriterion
  intro S
  constructor
  intro p q
  let V := Over.mk S.i₂
  let d := Spec.map (CommRingCat.ofHom (algebraMap S.R S.K))
  let W := Over.mk (d ≫ S.i₂)
  let t : W ⟶ V := Over.homMk d
  let x : V ⟶ R.X := Over.homMk p.l p.fac_right
  let y : V ⟶ R.X := Over.homMk q.l q.fac_right
  have : IsAffine V.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of S.R)))
  obtain ⟨n, a, b, ha, hb⟩ := commonStage R x y
  have he : t ≫ x = t ≫ y := Over.OverMorphism.ext (p.fac_left.trans q.fac_left.symm)
  have hab := (agree_iff R ha hb t t).mp he
  have hd : d ≫ a.left = d ≫ b.left := congrArg CommaMorphism.left hab
  let sq : ValuativeCommSq (M.X n).hom :=
    ⟨S.R, S.K, d ≫ a.left, S.i₂, ⟨by rw [Category.assoc, Over.w]; rfl⟩⟩
  let a' : sq.commSq.LiftStruct := ⟨a.left, rfl, Over.w a⟩
  let b' : sq.commSq.LiftStruct := ⟨b.left, hd.symm, Over.w b⟩
  have := isProper_of_isProjectiveMorphism _ (hp n)
  have := IsSeparated.valuativeCriterion (M.X n).hom sq
  have h : a = b := Over.OverMorphism.ext
    (congrArg CommSq.LiftStruct.l (Subsingleton.elim a' b'))
  have hxy : x = y := by
    simpa using (agree_iff R ha hb (𝟙 V) (𝟙 V)).mpr (by rw [h])
  exact CommSq.LiftStruct.ext (congrArg CommaMorphism.left hxy)

private theorem affineLift {V : Over (Spec k)} [IsAffine V.left] [IsReduced V.left]
    {n : ℕ} (b : V ⟶ M.X n) : ∃ x : V ⟶ R.X, Agrees R x b := by
  obtain ⟨A, ⟨e⟩⟩ := Langlands.IndSchemePresentation.affineTest V
  obtain ⟨z, hz⟩ := (R.image A (M.points n A (e.inv ≫ b))).mpr
    ⟨n, V, inferInstance, e.inv, b, rfl⟩
  refine ⟨e.hom ≫ z, agrees_of_affine R e ?_⟩
  rw [e.inv_hom_id_assoc, hz]

private theorem stageMap {Z : Over (Spec k)} [IsReduced Z.left] {n : ℕ} (i : Z ⟶ M.X n) :
    ∃ j : Z ⟶ R.X, Agrees R j i := by
  let C := Z.left.affineCover
  let U (l : C.I₀) := Over.mk (C.f l ≫ Z.hom)
  let u (l : C.I₀) : U l ⟶ Z := Over.homMk (C.f l)
  have (l : C.I₀) : IsAffine (U l).left := inferInstanceAs (IsAffine (Z.left.affineCover.X l))
  have (l : C.I₀) : IsReduced (U l).left := isReduced_of_isOpenImmersion (C.f l)
  choose g hg using fun l => affineLift R (u l ≫ i)
  let m (l : C.I₀) := (g l).left
  have hm (l r : C.I₀) : pullback.fst (C.f l) (C.f r) ≫ m l =
      pullback.snd (C.f l) (C.f r) ≫ m r := by
    let W := Over.mk (pullback.fst (C.f l) (C.f r) ≫ (U l).hom)
    let a : W ⟶ U l := Over.homMk (pullback.fst _ _)
    let b : W ⟶ U r := Over.homMk (pullback.snd (C.f l) (C.f r))
      (pullback.condition_assoc _).symm
    have h : a ≫ u l = b ≫ u r := Over.OverMorphism.ext pullback.condition
    exact congrArg CommaMorphism.left ((agree_iff R (hg l) (hg r) a b).mpr
      (by rw [← Category.assoc, h, Category.assoc]))
  let d := C.glueMorphisms m hm
  have hd (l) : C.f l ≫ d = m l := C.ι_glueMorphisms m hm l
  have hw : d ≫ R.X.hom = Z.hom := by
    apply C.hom_ext
    intro l
    rw [← Category.assoc, hd]
    exact Over.w (g l)
  let j : Z ⟶ R.X := Over.homMk d hw
  have hj (l) : u l ≫ j = g l := Over.OverMorphism.ext (hd l)
  refine ⟨j, fun A z => ?_⟩
  obtain ⟨y, hy⟩ := (R.image A (M.points n A (z ≫ i))).mpr
    ⟨n, Z, inferInstance, z, i, rfl⟩
  let T := (algSpec k).obj (op A)
  have hy' : Agrees R y (z ≫ i) := agrees_of_affine R (Iso.refl T) (by
    change R.points A (𝟙 _ ≫ y) = M.points n A (𝟙 _ ≫ z ≫ i)
    rw [Category.id_comp, Category.id_comp, hy])
  rw [← hy]
  apply congrArg (R.points A)
  apply Over.OverMorphism.ext
  let D : T.left.OpenCover.{u} := C.pullback₁ z.left
  apply D.hom_ext
  intro l
  change C.I₀ at l
  let W := Over.mk (D.f l ≫ T.hom)
  let a : W ⟶ T := Over.homMk (D.f l)
  let b : W ⟶ U l := Over.homMk (C.pullbackHom z.left l) (by
    change _ ≫ C.f l ≫ Z.hom = _
    erw [← Category.assoc, C.pullbackHom_map z.left l, Category.assoc, Over.w]
    rfl)
  have hab : b ≫ u l = a ≫ z := Over.OverMorphism.ext (C.pullbackHom_map z.left l)
  have he : b ≫ g l = a ≫ y := (agree_iff R (hg l) hy' b a).mpr
    (by rw [← Category.assoc, hab, Category.assoc])
  have h : a ≫ z ≫ j = a ≫ y := by rw [← Category.assoc, ← hab, Category.assoc, hj, he]
  exact congrArg CommaMorphism.left h

private theorem closedStage {Z : Over (Spec k)} {n : ℕ} (i : Z ⟶ M.X n) [IsClosedImmersion i.left]
    (j : Z ⟶ R.X) (h : Agrees R j i) [IsSeparated R.X.hom] [IsProper Z.hom] :
    IsClosedImmersion j.left := by
  have : Mono i := Over.mono_of_mono_left i
  have : Mono j := ⟨fun a b e => (cancel_mono i).mp ((agree_iff R h h a b).mp e)⟩
  have : IsProper (j.left ≫ R.X.hom) := by rw [Over.w]; infer_instance
  exact (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨IsProper.of_comp _ R.X.hom,
    inferInstance⟩

end ProjectiveReduction

open ProjectiveReduction

/-- The reduced stages of an ind-projective presentation give projective
closed subschemes of its separated scheme reduction. -/
theorem projectiveReduction : ProjectiveReductionStatement.{u,v} := by
  intro K _ F M hp R
  have := R.finiteType
  have := LocallyOfFiniteType.isLocallyNoetherian R.X.hom
  have hs := separated R hp
  refine ⟨hs, fun n => ?_⟩
  let I := Scheme.IdealSheafData.vanishingIdeal (⊤ : TopologicalSpace.Closeds (M.X n).left)
  let Z := Over.mk (I.subschemeι ≫ (M.X n).hom)
  let i : Z ⟶ M.X n := Over.homMk I.subschemeι
  have hi : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
  have hr : IsReduced Z.left := isReduced_vanishingIdeal_subscheme _
  have hz : IsProjectiveMorphism Z.hom := by
    obtain ⟨m, p, h, he⟩ := hp n
    refine ⟨m, i.left ≫ p, inferInstance, ?_⟩
    rw [Category.assoc, he, Over.w]
  have := isProper_of_isProjectiveMorphism _ hz
  obtain ⟨j, hj⟩ := stageMap R i
  have h : Set.range i.left = Set.univ := range_subschemeι_vanishingIdeal _
  exact ⟨Z, i, j, hr, hz, hi, ⟨Set.range_eq_univ.mp h⟩, closedStage R i j hj, hj⟩

end Langlands.IndSchemePresentation
