import Langlands.AbelianScheme.CurveAbelDifference

/-! # Base change of the Abel difference map -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite Scheme
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
  {b : S' ⟶ S} {q : X' ⟶ X}

private theorem isHilbertSubscheme_comap_iso {T : Over S} {T' : Over S'}
    (a : pullback f' T'.hom ≅ pullback f T.hom) (e : T'.left ≅ T.left)
    (ha : a.hom ≫ pullback.snd f T.hom = pullback.snd f' T'.hom ≫ e.hom)
    {d : ℕ} {I : (pullback f T.hom).IdealSheafData} (hI : IsHilbertSubscheme f d T I) :
    IsHilbertSubscheme f' d T' (I.comap a.hom) := by
  have hsq : IsPullback ((I.comapIso a.hom).hom ≫ pullback.snd _ _)
      ((I.comap a.hom).subschemeι ≫ pullback.snd f' T'.hom)
      (I.subschemeι ≫ pullback.snd f T.hom) e.hom := by
    have hb : IsPullback a.hom (pullback.snd f' T'.hom) (pullback.snd f T.hom) e.hom :=
      IsPullback.of_horiz_isIso ⟨ha⟩
    exact ((IsPullback.of_hasPullback a.hom I.subschemeι).flip.paste_vert hb).of_iso'
      (I.comapIso _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp) (by simp)
  obtain ⟨hfin, hflat, hfp, hrank⟩ := hI
  refine ⟨MorphismProperty.of_isPullback hsq hfin, MorphismProperty.of_isPullback hsq hflat,
    MorphismProperty.of_isPullback hsq hfp, fun t ↦ ?_⟩
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hsq]
  exact hrank _

private lemma pullbackIsoOfIsPullback_inv_snd (h : IsPullback q f' f b) (T : Over S') :
    (pullbackIsoOfIsPullback h T).inv ≫ pullback.snd f' T.hom =
      pullback.snd f (T.hom ≫ b) := by
  rw [← pullbackIsoOfIsPullback_hom_snd h T, Iso.inv_hom_id_assoc]

private def hilbertPresheafEquivOfIsPullback (h : IsPullback q f' f b) (d : ℕ) (T : Over S') :
    (hilbertPresheaf f d).obj (.op ((Over.map b).obj T)) ≃
      (hilbertPresheaf f' d).obj (.op T) where
  toFun D := ⟨D.1.comap (pullbackIsoOfIsPullback h T).hom,
    isHilbertSubscheme_comap_iso (T := (Over.map b).obj T) (T' := T)
      (pullbackIsoOfIsPullback h T) (Iso.refl T.left)
      ((pullbackIsoOfIsPullback_hom_snd h T).trans (Category.comp_id _).symm) D.2⟩
  invFun D := ⟨D.1.comap (pullbackIsoOfIsPullback h T).inv,
    isHilbertSubscheme_comap_iso (T := T) (T' := (Over.map b).obj T)
      (pullbackIsoOfIsPullback h T).symm (Iso.refl T.left)
      ((pullbackIsoOfIsPullback_inv_snd h T).trans (Category.comp_id _).symm) D.2⟩
  left_inv D := Subtype.ext (by
    change (D.1.comap (pullbackIsoOfIsPullback h T).hom).comap
      (pullbackIsoOfIsPullback h T).inv = D.1
    rw [← IdealSheafData.comap_comp, Iso.inv_hom_id, IdealSheafData.comap_id])
  right_inv D := Subtype.ext (by
    change (D.1.comap (pullbackIsoOfIsPullback h T).inv).comap
      (pullbackIsoOfIsPullback h T).hom = D.1
    rw [← IdealSheafData.comap_comp, Iso.hom_inv_id, IdealSheafData.comap_id])

/-- The Hilbert functor after base change is the restriction of the original Hilbert functor. -/
def hilbertPresheafIsoOfIsPullback (h : IsPullback q f' f b) (d : ℕ) :
    (Over.map b).op ⋙ hilbertPresheaf f d ≅ hilbertPresheaf f' d :=
  NatIso.ofComponents (fun T ↦ (hilbertPresheafEquivOfIsPullback h d T.unop).toIso)
    (fun {_ _} φ ↦ by
      ext D
      apply Subtype.ext
      change (D.1.comap (baseChangeMap f ((Over.map b).map φ.unop))).comap
          (pullbackIsoOfIsPullback h _).hom =
        (D.1.comap (pullbackIsoOfIsPullback h _).hom).comap (baseChangeMap f' φ.unop)
      rw [← IdealSheafData.comap_comp, ← IdealSheafData.comap_comp,
        pullbackIsoOfIsPullback_hom_comp_baseChangeMap])

lemma pic_map_abelClass_of_isPullback {k K : Type u} [Field k] [Field K]
    {c : X ⟶ Spec (.of k)} {c' : X' ⟶ Spec (.of K)} {b : Spec (.of K) ⟶ Spec (.of k)}
    (h : IsPullback q c' c b) [SmoothOfRelativeDimension 1 c] [SmoothOfRelativeDimension 1 c']
    {d : ℕ} {T : Over (Spec (.of K))}
    (D : (hilbertPresheaf c d).obj (.op ((Over.map b).obj T))) :
    Pic.map (pullbackIsoOfIsPullback h T).hom (abelClass c (T := (Over.map b).obj T) D) =
      abelClass c' (T := T) ((hilbertPresheafIsoOfIsPullback h d).hom.app (.op T) D) := by
  let E := (hilbertPresheafIsoOfIsPullback h d).hom.app (.op T) D
  have hE : E.1 = D.1.comap (pullbackIsoOfIsPullback h T).hom := rfl
  obtain ⟨e⟩ := D.2.isInvertible.nonempty_pullback_dual_toModules_iso
    (pullbackIsoOfIsPullback h T).hom (hE ▸ E.2.isInvertible)
  exact Pic.eq_iff_nonempty_iso.2 ⟨fromSkeletonToSkeletonIso _ ≪≫
    (Modules.pullback _).mapIso (abelClassIso c D) ≪≫ e ≪≫
    (eqToIso (congrArg (fun I : (pullback c' T.hom).IdealSheafData ↦ I.toModulesᵛ) hE)).symm ≪≫
    (abelClassIso c' E).symm⟩

section FieldExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {C C' : Scheme.{u}} [C.Over (Spec (.of k))] [C'.Over (Spec (.of K))]

local notation "c" => (C ↘ Spec (CommRingCat.of k))
local notation "cK" => (C' ↘ Spec (CommRingCat.of K))
local notation "bK" => Spec.map (CommRingCat.ofHom (algebraMap k K))
set_option quotPrecheck false in
local notation "η" => toSheafify (Scheme.fppfTopology.over (Spec (CommRingCat.of k)))
  (picardSubfunctorDegree c 0).toFunctor
set_option quotPrecheck false in
local notation "ηK" => toSheafify (Scheme.fppfTopology.over (Spec (CommRingCat.of K)))
  (picardSubfunctorDegree cK 0).toFunctor

variable [SmoothOfRelativeDimension 1 (C ↘ Spec (.of k))]
  [SmoothOfRelativeDimension 1 (C' ↘ Spec (.of K))]
  [IsProper (C ↘ Spec (.of k))] [IsProper (C' ↘ Spec (.of K))]

private lemma divisorDifference_baseChange (q : C' ⟶ C) (h : IsPullback q cK c bK)
    {d : ℕ} {T : Over (Spec (.of K))}
    (D E : (hilbertPresheaf c d).obj (.op ((Over.map bK).obj T))) :
    (picardFunctorDegreeIsoOfIsPullback q h 0).hom.app (.op T)
        ((η).app _ (curveDivisorDifference c D E)) =
      (ηK).app _ (curveDivisorDifference cK
        ((hilbertPresheafIsoOfIsPullback h d).hom.app (.op T) D)
        ((hilbertPresheafIsoOfIsPullback h d).hom.app (.op T) E)) := by
  let L := curveDivisorDifference c D E
  refine (picardFunctorDegreeIsoOfIsPullback_hom_app_toSheafify q h 0 T L.1 L.2).trans ?_
  apply congrArg ((ηK).app (.op T))
  apply Subtype.ext
  change Pic.map (pullbackIsoOfIsPullback h T).hom (abelClass c D * (abelClass c E)⁻¹) = _
  rw [← Pic.mapHom_apply, map_mul, map_inv, Pic.mapHom_apply, Pic.mapHom_apply,
    pic_map_abelClass_of_isPullback h, pic_map_abelClass_of_isPullback h]
  rfl

/-- For the transported representations, the Abel difference map of the base-changed
curve is the base change of the Abel difference map under the product comparison. -/
theorem exists_curveAbelDifferenceMap_baseChange (q : C' ⟶ C) (h : IsPullback q cK c bK)
    {J : Over (Spec (.of k))} (r : (picardFunctorDegree c 0).obj.RepresentableBy J)
    {d : ℕ} {H : Over (Spec (.of k))} (e : (hilbertPresheaf c d).RepresentableBy H) :
    ∃ (rK : (picardFunctorDegree cK 0).obj.RepresentableBy ((Over.pullback bK).obj J))
      (eK : (hilbertPresheaf cK d).RepresentableBy ((Over.pullback bK).obj H)),
      CartesianMonoidalCategory.prodComparison (Over.pullback bK) H H ≫
          curveAbelDifferenceMap cK rK eK = (Over.pullback bK).map (curveAbelDifferenceMap c r e) := by
  obtain ⟨rK, hrK⟩ := exists_representableBy_picardFunctorDegree_pullback_homEquiv q h 0 r
  let F := Over.pullback bK
  let A := Over.mapPullbackAdj bK
  let i := hilbertPresheafIsoOfIsPullback h d
  let eK := (e.ofAdjunction A).ofIso i
  refine ⟨rK, eK, ?_⟩
  let T := F.obj (H ⊗ H)
  let p : (Over.map bK).obj T ⟶ H ⊗ H := A.counit.app _
  let D := e.homEquiv (p ≫ fst H H)
  let E := e.homEquiv (p ≫ snd H H)
  have hp : (A.homEquiv T (H ⊗ H)).symm (𝟙 T) = p := by
    rw [A.homEquiv_counit, CategoryTheory.Functor.map_id (Over.map bK), Category.id_comp]
  have hAdj {Y : Over (Spec (.of k))} (f : H ⊗ H ⟶ Y) :
      A.homEquiv T Y (p ≫ f) = F.map f := by
    rw [A.homEquiv_naturality_right, ← hp, Equiv.apply_symm_apply, Category.id_comp]
  have heK (U : (hilbertPresheaf c d).obj (.op ((Over.map bK).obj T))) :
      eK.homEquiv.symm (i.hom.app (.op T) U) =
        A.homEquiv T H (e.homEquiv.symm U) := by
    rw [Equiv.symm_apply_eq]
    simp only [eK, Functor.RepresentableBy.ofIso, Equiv.trans_apply, Iso.toEquiv_fun, Iso.app_hom,
      Functor.RepresentableBy.ofAdjunction_homEquiv]
    erw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hLift : lift (e.homEquiv.symm D) (e.homEquiv.symm E) = p := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [lift_fst, lift_snd, D, E, Equiv.symm_apply_apply]
  have hComp : lift (eK.homEquiv.symm (i.hom.app (.op T) D))
      (eK.homEquiv.symm (i.hom.app (.op T) E)) = CartesianMonoidalCategory.prodComparison F H H := by
    rw [heK, heK]
    simp only [D, E, Equiv.symm_apply_apply, hAdj, CartesianMonoidalCategory.prodComparison]
  calc
    _ = rK.homEquiv.symm ((ηK).app _ (curveDivisorDifference cK
          (i.hom.app (.op T) D) (i.hom.app (.op T) E))) :=
      hComp ▸ lift_comp_curveAbelDifferenceMap cK rK eK
        (i.hom.app (.op T) D) (i.hom.app (.op T) E)
    _ = A.homEquiv T J (r.homEquiv.symm ((η).app _ (curveDivisorDifference c D E))) := by
      rw [← divisorDifference_baseChange q h D E]
      exact hrK T ((η).app (.op ((Over.map bK).obj T)) (curveDivisorDifference c D E))
    _ = _ := by
      rw [← lift_comp_curveAbelDifferenceMap c r e D E, hLift, hAdj]

end FieldExtension

end Langlands.AbelianScheme
