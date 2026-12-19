import Langlands.Endoscopy.Weighted.CentralizerCover

/-! # The preimage of a face Levi subgroup in the simply connected cover

Proof of `FaceCoverStatement` (Waldspurger 2009, §1.3 and §4.4): the preimage `L_sc` in `D_SC`
of a face Levi subgroup `L_Q` of `D` is the fiber product `L_Q ×_D D_SC` in the category of group
schemes. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u v w w'

namespace Langlands.GroupScheme

variable {S : Scheme.{u}} {G H K : GroupScheme S}

/-- The fiber product of a group-scheme homomorphism `i : K ⟶ G` and `f : H ⟶ G` is a pullback
of the underlying morphisms of schemes over `S`. -/
theorem isPullback_pullback_hom (i : K ⟶ G) (f : H ⟶ G) :
    IsPullback (pullback.fst i f).hom.hom (pullback.snd i f).hom.hom i.hom.hom f.hom.hom :=
  IsPullback.map (Grp.forget (Over S)) (IsPullback.of_hasPullback i f)

namespace SubgroupFunctor

/-- If `i : K ⟶ G` represents `F`, then the second projection of the fiber product of `i` and
`f : H ⟶ G` represents the preimage `f⁻¹ F`. -/
theorem IsRepresentedBy.comap_pullback_snd {F : SubgroupFunctor G} {i : K ⟶ G}
    (hi : F.IsRepresentedBy i) (f : H ⟶ G) : (F.comap f).IsRepresentedBy (pullback.snd i f) := by
  have hp := isPullback_pullback_hom i f
  have : Mono i.hom.hom := hi.1
  refine ⟨hp.mono_snd_of_mono, ?_⟩
  ext U x
  rw [mem_range, mem_comap, ← hi.2, mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y ≫ (pullback.fst i f).hom.hom, by rw [Category.assoc, hp.w, Category.assoc]⟩
  · rintro ⟨z, hz⟩
    exact ⟨hp.lift z x hz, hp.lift_snd _ _ _⟩

end SubgroupFunctor

end Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted

open GroupScheme

/-- **The preimages of the face Levi subgroups** (Waldspurger 2009, §1.3, §4.4): the preimage
`L_sc` of a face Levi subgroup `L_Q` in `D_SC` is the fiber product of `L_Q ⟶ D` and
`D_SC ⟶ D_der ⟶ D`. -/
theorem faceCover : FaceCoverStatement.{u, v, w, w'} := by
  intro F _ _ _ _ G M _ _ X B U m T H _ _ i j P C L A Q FLv Cv
  have hp := IsPullback.map (Over.forget _)
    (isPullback_pullback_hom FLv.incl (Cv.πD ≫ Cv.d))
  have : IsAffine FLv.group.X.left := isAffine_of_isAffineHom FLv.group.X.hom
  have hsnd : IsAffineHom (pullback.snd FLv.incl (Cv.πD ≫ Cv.d)).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hp
      (isAffineHom_of_isAffine FLv.incl.hom.hom.left)
  refine ⟨{ group := pullback FLv.incl (Cv.πD ≫ Cv.d)
            affine := ?_
            incl := pullback.snd FLv.incl (Cv.πD ≫ Cv.d)
            represents := FLv.represents.comap_pullback_snd (Cv.πD ≫ Cv.d)
            π := pullback.fst FLv.incl (Cv.πD ≫ Cv.d)
            map := pullback.condition
            rS := pullback.lift (Cv.πR ≫ FLv.rL) Cv.iR ?_
            inLevi := pullback.lift_snd _ _ _ }⟩
  · rw [← Over.w (pullback.snd FLv.incl (Cv.πD ≫ Cv.d)).hom.hom]
    infer_instance
  · rw [Category.assoc, FLv.inLevi, Cv.leviMap]

end Langlands.Endoscopy.Weighted
