import Langlands.Cohomology.ArtinComparison.ConstantEffacementInduction
import Langlands.Cohomology.ArtinComparison.SmoothComplexLocallyConnected
import Langlands.Cohomology.DerivedCycleLifting
import Langlands.Topology.LocalHomeomorphPullbackSections
import Langlands.Topology.SectionLiftCover
import Langlands.Topology.SectionLiftPullback
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Topology.Covering.Basic

/-! # Degree-one local effacement from the algebraization of finite coverings -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Langlands.Cohomology.DerivedCycleLifting
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Algebraization of finite covering spaces of smooth affine complex schemes: for a
smooth affine scheme `X` over `ℂ`, every surjective covering map `π : T ⟶ X(ℂ)` with
finite fibres is isomorphic over `X(ℂ)` to the complex points of a finite étale
`X`-scheme, with its map to `X(ℂ)` given by `classicalSiteMap`. -/
def AffineRiemannExistenceStatement : Prop :=
  ∀ (X : Over (Spec (.of ℂ))) [Smooth X.hom] [IsAffine X.left]
    (T : TopCat) (π : T ⟶ complexPoints X),
    IsCoveringMap π → Function.Surjective π → (∀ x, Finite {t : T // π t = x}) →
      ∃ (U : X.left.Etale) (_ : IsFinite U.hom) (e : ((classicalSiteMap X).obj U).left ≅ T),
        e.hom ≫ π = ((classicalSiteMap X).obj U).hom

/-- A section of the degree-one cycle object of an injective resolution of a finite
constant sheaf lifts to the initial resolution term after ordinary pullback to the
complex points of a pointed étale neighborhood, given the algebraization of finite
covering spaces. -/
private theorem exists_pullbackLift (hRE : AffineRiemannExistenceStatement)
    (Y : Over (Spec (.of ℂ))) [Smooth Y.hom] [IsAffine Y.left]
    (R : Type) [CommRing R] (M : ModuleCat.{0} R) [Finite M] (y : complexPoints Y)
    (I : InjectiveResolution
      ((constantSheaf (Opens.grothendieckTopology (complexPoints Y)) (ModuleCat.{0} R)).obj M))
    (s : (I.cocomplex.cycles 1).obj.obj (op ⊤)) :
    ∃ (U : Y.left.Etale) (_u : (complexEtalePoint Y y).fiber.obj U)
      (b : ((TopCat.Sheaf.pullback (ModuleCat.{0} R) ((classicalSiteMap Y).obj U).hom).obj
        (I.cocomplex.X 0)).obj.obj (op ⊤)),
      ((TopCat.Sheaf.pullback (ModuleCat.{0} R) ((classicalSiteMap Y).obj U).hom).map
          (I.cocomplex.toCycles 0 1)).hom.app (op ⊤) b =
        TopCat.Sheaf.pullbackOpenSection ((classicalSiteMap Y).obj U).hom
          (I.cocomplex.cycles 1) ⊤ s := by
  let T := complexPoints Y
  let K := degreeOneCycles I
  have hK : K.ShortExact := degreeOneCycles_shortExact I
  have : LocallyConnectedSpace T := locallyConnectedSpace_complexPoints_of_smooth Y
  let E := TopCat.of (TopCat.Presheaf.sectionLiftPresheaf K.g.hom s).EtaleSpace
  let π := TopCat.Presheaf.sectionLiftProjection K.g s
  have hs : Function.Surjective π := TopCat.Presheaf.sectionLifts_surjective K s hK
  have hπ : IsCoveringMap π := TopCat.Presheaf.isCoveringMap_sectionLifts K s hK M (Iso.refl _)
  have hf (x : T) : Finite {t : E // π t = x} :=
    TopCat.Presheaf.finite_fiber_sectionLifts K s hK M (Iso.refl _) x
  obtain ⟨U, _, e, he⟩ := hRE Y E π hπ hs hf
  let A := (classicalSiteMap Y).obj U
  obtain ⟨w, hw⟩ := hs y
  let z := e.inv w
  have hz : A.hom z = y := by
    have hew : e.hom z = w := by
      change (e.inv ≫ e.hom) w = w
      rw [Iso.inv_hom_id]
      rfl
    exact (ConcreteCategory.congr_hom he z).symm.trans ((congrArg (fun a => π a) hew).trans hw)
  let v : (complexEtalePoint Y y).fiber.obj U := Over.homMk z.left
    (congrArg (fun x : T => x.left) hz)
  refine ⟨U, v, ?_⟩
  have hend := TopCat.Presheaf.exists_pullbackSectionLift K.g s e.hom
  change ∃ b : ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (e.hom ≫ π)).obj K.X₂).obj.obj (op ⊤),
    ((TopCat.Sheaf.pullback (ModuleCat.{0} R) (e.hom ≫ π)).map K.g).hom.app (op ⊤) b =
      TopCat.Sheaf.pullbackOpenSection (e.hom ≫ π) K.X₃ ⊤ s at hend
  rw [he] at hend
  exact hend

/-- Evaluation of the direct image on an étale object, identified with ordinary
global sections of the restricted sheaf, is restriction along a fixed arrow of the
site of local homeomorphisms. -/
private theorem exists_sectionsOnEtaleObjectIso_hom_app
    (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]
    (U : X.left.Etale) :
    ∃ p : (TopCat.LocalHomeomorphOver.post ((classicalSiteMap X).obj U).hom
        ((classicalSiteMap X).obj U).prop).obj
          ((TopCat.LocalHomeomorphOver.opensInclusion ((classicalSiteMap X).obj U).left).obj ⊤) ⟶
        (classicalSiteMap X).obj U,
      ∀ Z, (sectionsOnEtaleObjectIso X R U).hom.app Z =
        ((TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X)
          (ModuleCat.{0} R)).functor.obj Z).obj.map p.op := by
  let A := (classicalSiteMap X).obj U
  let e := (opensTopIsTerminal A.left).uniqueUpToIso
    (MorphismProperty.Over.mkIdTerminal TopCat.isLocalHomeomorph A.left)
  refine ⟨(TopCat.LocalHomeomorphOver.post A.hom A.prop).map e.hom ≫
    (MorphismProperty.Over.isoMk (Iso.refl _) (by
      change 𝟙 A.left ≫ A.hom = 𝟙 A.left ≫ A.hom
      rfl) : (TopCat.LocalHomeomorphOver.post A.hom A.prop).obj
        (MorphismProperty.Over.mk ⊤ (𝟙 A.left) (TopCat.isLocalHomeomorph.id_mem A.left)) ≅ A).hom,
    fun Z => ?_⟩
  change _ ≫ 𝟙 _ = _
  exact Category.comp_id _

/-- Algebraization of finite covering spaces of smooth affine complex schemes gives
the degree-one case of local effacement for finite constant classical coefficients. -/
theorem artinConstantLocalEffacementDegreeOne_of_affineRiemannExistence
    (hRE : AffineRiemannExistenceStatement) : ArtinConstantLocalEffacementDegreeOneStatement := by
  intro X _ _ R _ M _ x
  let T := complexPoints X
  let C := (constantSheaf (Opens.grothendieckTopology T) (ModuleCat.{0} R)).obj M
  let Γ := sectionsOnEtaleObject X R (identityEtaleObject X.left)
  have : Γ.Additive :=
    inferInstanceAs (sectionsOnEtaleObject X R (identityEtaleObject X.left)).Additive
  have : PreservesFiniteLimits Γ :=
    inferInstanceAs (PreservesFiniteLimits (directImage X R ⋙
      sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{0} R) ⋙
        (evaluation X.left.Etaleᵒᵖ (ModuleCat.{0} R)).obj (op (identityEtaleObject X.left))))
  change ∀ a : (Γ.rightDerived (0 + 1)).obj C, _
  intro a
  let I := injectiveResolution C
  obtain ⟨c, rfl⟩ := classOfCycle_surjective I Γ (0 + 1) a
  let ET := TopCat.LocalHomeomorphOver.opensSheafEquiv T (ModuleCat.{0} R)
  let Zc := I.cocomplex.cycles 1
  let O := (classicalSiteMap X).obj (identityEtaleObject X.left)
  have hY : IsIso ((complexEtaleOver X).obj (identityEtaleObject X.left)).hom := by
    have : IsIso ((Over.forget _).map ((complexEtaleOver X).obj (identityEtaleObject X.left)).hom) :=
      inferInstanceAs (IsIso (𝟙 X.left))
    exact isIso_of_reflects_iso _ (Over.forget _)
  have hO : IsIso O.hom := inferInstanceAs
    (IsIso ((Langlands.AlgebraicGeometry.PointTopology.schemePointTopCatFunctor ℂ ℂ).map ((complexEtaleOver X).obj (identityEtaleObject X.left)).hom))
  let O' := (TopCat.LocalHomeomorphOver.opensInclusion T).obj ⊤
  let t : O' ⟶ O := MorphismProperty.Over.homMk (O'.hom ≫ inv O.hom) (by simp)
  let s : (I.cocomplex.cycles 1).obj.obj (op ⊤) :=
    (ET.unitIso.inv.app Zc).hom.app (op ⊤) ((ET.functor.obj Zc).obj.map t.op c)
  obtain ⟨U, v, b', hb'⟩ := exists_pullbackLift hRE X R M x I s
  let A := (classicalSiteMap X).obj U
  let h : U ⟶ identityEtaleObject X.left := MorphismProperty.Over.homMk U.hom (Category.comp_id _)
  refine ⟨U, h, v, ?_⟩
  let Δ := sectionsOnEtaleObject X R U
  have : Δ.Additive := inferInstanceAs (sectionsOnEtaleObject X R U).Additive
  have : PreservesFiniteLimits Δ :=
    inferInstanceAs (PreservesFiniteLimits (directImage X R ⋙
      sheafToPresheaf X.left.smallEtaleTopology (ModuleCat.{0} R) ⋙
        (evaluation X.left.Etaleᵒᵖ (ModuleCat.{0} R)).obj (op U)))
  let ρ := TopCat.LocalHomeomorphOver.restrictionIsoOrdinary A.hom A.prop R
  let ψ : Δ ≅ TopCat.Sheaf.pullback (ModuleCat.{0} R) A.hom ⋙
      Langlands.Sheaf.CompactSupport.globalSections (X := A.left) (R := R) :=
    sectionsOnEtaleObjectIso X R U ≪≫
      Functor.isoWhiskerRight ρ (Langlands.Sheaf.CompactSupport.globalSections (X := A.left) (R := R))
  let τ := sectionsOnEtaleObjectMap X R h
  obtain ⟨p, hp⟩ := exists_sectionsOnEtaleObjectIso_hom_app X R U
  have harr : p ≫ (classicalSiteMap X).map h =
      TopCat.LocalHomeomorphOver.topRestrictionArrow A.hom A.prop ≫ t := by
    apply MorphismProperty.Over.Hom.ext
    rw [← cancel_mono O.hom]
    exact (MorphismProperty.Over.w (p ≫ (classicalSiteMap X).map h)).trans
      (MorphismProperty.Over.w (TopCat.LocalHomeomorphOver.topRestrictionArrow A.hom A.prop ≫ t)).symm
  have hinv : ∀ y, (ET.unitIso.hom.app Zc).hom.app (op ⊤)
      ((ET.unitIso.inv.app Zc).hom.app (op ⊤) y) = y := fun y => by
    rw [← ConcreteCategory.comp_apply, ← TopCat.Sheaf.comp_app, Iso.inv_hom_id_app]
    rfl
  have key : ψ.hom.app Zc (τ.app Zc c) =
      TopCat.Sheaf.pullbackOpenSection A.hom Zc ⊤ s := by
    rw [TopCat.LocalHomeomorphOver.pullbackOpenSection_top A.hom A.prop R Zc]
    change (ρ.hom.app Zc).hom.app (op ⊤) ((sectionsOnEtaleObjectIso X R U).hom.app Zc
      ((ET.functor.obj Zc).obj.map ((classicalSiteMap X).map h).op c)) =
        (ρ.hom.app Zc).hom.app (op ⊤) ((ET.functor.obj Zc).obj.map
          (TopCat.LocalHomeomorphOver.topRestrictionArrow A.hom A.prop).op
            ((ET.unitIso.hom.app Zc).hom.app (op ⊤) s))
    have e1 : (ET.functor.obj Zc).obj.map ((classicalSiteMap X).map h).op ≫
        (ET.functor.obj Zc).obj.map p.op = (ET.functor.obj Zc).obj.map t.op ≫
          (ET.functor.obj Zc).obj.map
            (TopCat.LocalHomeomorphOver.topRestrictionArrow A.hom A.prop).op := by
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, harr]
    rw [hinv, hp]
    exact congrArg (fun y => (ρ.hom.app Zc).hom.app (op ⊤) y) (ConcreteCategory.congr_hom e1 c)
  apply rightDerived_app_eq_zero_of_lift I Γ Δ τ 0 c ((ψ.inv.app (I.cocomplex.X 0)) b')
  rw [← ConcreteCategory.comp_apply, ← ψ.inv.naturality, ConcreteCategory.comp_apply]
  change ψ.inv.app Zc (((TopCat.Sheaf.pullback (ModuleCat.{0} R) A.hom).map
    (I.cocomplex.toCycles 0 1)).hom.app (op ⊤) b') = τ.app Zc c
  rw [hb', ← key, ← ConcreteCategory.comp_apply, Iso.hom_inv_id_app]
  rfl

end Langlands.Cohomology.ArtinComparison
