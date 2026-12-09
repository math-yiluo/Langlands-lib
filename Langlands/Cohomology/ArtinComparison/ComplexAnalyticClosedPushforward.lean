import Langlands.AlgebraicGeometry.PointTopology.SchemeClosedPointProofs
import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCohomologyFiniteness
import Langlands.Cohomology.TopologicalCohomologyClosedEmbedding
import StacksFrontier.Topology.Sheaves.Modules.Colimits

/-! # Cohomology and stalks under closed analytic direct image -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.Cohomology.TopologicalDerivedSections

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

set_option backward.isDefEq.respectTransparency false in
/-- Direct image commutes with passage to the sheaf of complex vector spaces. -/
def complexAnalyticModulePushforwardToComplexSheafIso (f : X ⟶ Y) :
    complexModulePushforward f ⋙ complexAnalyticModuleToComplexSheaf Y ≅
      complexAnalyticModuleToComplexSheaf X ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} ℂ) (complexPointMap f) := by
  refine NatIso.ofComponents (fun F ↦ ObjectProperty.isoMk _ ?_) ?_
  · refine NatIso.ofComponents (fun U ↦ ?_) ?_
    · let A : ModuleCat.{0} ℂ :=
        ((complexAnalyticModuleToComplexSheaf Y).obj ((complexModulePushforward f).obj F)).obj.obj U
      let B : ModuleCat.{0} ℂ :=
        ((TopCat.Sheaf.pushforward _ (complexPointMap f)).obj
          ((complexAnalyticModuleToComplexSheaf X).obj F)).obj.obj U
      let e : (A : Type) ≃ₗ[ℂ] (B : Type) :=
        { toFun := id
          invFun := id
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact e.toModuleIso
    · intro U V g
      ext s
      rfl
  · intro F G g
    apply ObjectProperty.hom_ext
    ext U s
    rfl

/-- For a closed immersion, the cohomology of the analytic direct image is the
cohomology of the original holomorphic module. -/
def complexAnalyticCohomologyClosedPushforwardIso (i : X ⟶ Y) [IsClosedImmersion i.left]
    (q : ℕ) (F : SheafOfModules.{0} (complexHolomorphicRings X)) :
    (complexAnalyticModuleCohomology Y q).obj ((complexModulePushforward i).obj F) ≅
      (complexAnalyticModuleCohomology X q).obj F := by
  let f := complexPointMap i
  let B := (complexAnalyticModuleToComplexSheaf X).obj F
  have hi : IsClosedEmbedding f := isClosedEmbedding_schemeClosedPointMap ℂ (S := ℂ) i
  let a := cohomologyPushforwardMap ℂ f q (𝟙 ((TopCat.Sheaf.pushforward _ f).obj B))
  have ha : IsIso a :=
    isIso_cohomologyPushforwardMap_closedImage ℂ f hi.isInducing hi.isClosed_range B q
  let e := @asIso _ _ _ _ a ha
  exact (ordinaryCohomology (complexPoints Y) ℂ q).mapIso
    ((complexAnalyticModulePushforwardToComplexSheafIso i).app F) ≪≫ e

/-- Cohomology is preserved by analytic direct image along a closed immersion. -/
def ComplexAnalyticClosedPushforwardCohomologyStatement : Prop :=
  ∀ {X Y : Over (Spec (.of ℂ))} (i : X ⟶ Y) [IsClosedImmersion i.left]
    (q : ℕ) (F : SheafOfModules.{0} (complexHolomorphicRings X)),
    Nonempty ((complexAnalyticModuleCohomology Y q).obj ((complexModulePushforward i).obj F) ≅
      (complexAnalyticModuleCohomology X q).obj F)

/-- The canonical comparison gives the cohomology isomorphism. -/
theorem complexAnalyticClosedPushforwardCohomology :
    ComplexAnalyticClosedPushforwardCohomologyStatement :=
  fun i _ q F ↦ ⟨complexAnalyticCohomologyClosedPushforwardIso i q F⟩

set_option backward.isDefEq.respectTransparency false in
/-- Analytic direct image along an inducing map preserves and reflects surjectivity
on the stalk at a source point. -/
theorem surjective_stalkMap_complexModulePushforward_iff (f : X ⟶ Y)
    (hf : IsInducing (complexPointMap f)) (x : complexPoints X)
    {F G : SheafOfModules.{0} (complexHolomorphicRings X)} (g : F ⟶ G) :
    Function.Surjective
        (SheafOfModules.stalkMap (complexHolomorphicRings Y) (complexPointMap f x)
          ((complexModulePushforward f).map g)).hom ↔
      Function.Surjective (SheafOfModules.stalkMap (complexHolomorphicRings X) x g).hom := by
  let p := complexPointMap f
  let C := AddCommGrpCat.{0}
  let forX := (SheafOfModules.toSheaf (complexHolomorphicRings X)) ⋙ TopCat.Sheaf.forget C _
  let dir := TopCat.Presheaf.pushforward C p
  let a := forX.map g
  let eF := (forX.obj F).stalkPushforward C p x
  let eG := (forX.obj G).stalkPushforward C p x
  have : IsIso eF := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    C hf (forX.obj F) x
  have : IsIso eG := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    C hf (forX.obj G) x
  let u := (TopCat.Presheaf.stalkFunctor C (p x)).map (dir.map a)
  let v := (TopCat.Presheaf.stalkFunctor C x).map a
  have he : u ≫ eG = eF ≫ v := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hx
    dsimp only [u, v, eF, eG]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc,
      TopCat.Presheaf.stalkPushforward_germ C p (forX.obj G) U x hx,
      TopCat.Presheaf.stalkPushforward_germ_assoc C p (forX.obj F) U x hx,
      TopCat.Presheaf.stalkFunctor_map_germ]
    rfl
  change Function.Surjective u.hom ↔ Function.Surjective v.hom
  have h (z) : eG.hom (u.hom z) = v.hom (eF.hom z) := ConcreteCategory.congr_hom he z
  have hF := ConcreteCategory.bijective_of_isIso eF
  have hG := ConcreteCategory.bijective_of_isIso eG
  constructor
  · intro hu z
    obtain ⟨z', hz'⟩ := hG.surjective z
    obtain ⟨w, hw⟩ := hu z'
    exact ⟨eF.hom w, (h w).symm.trans (hw ▸ hz')⟩
  · intro hv z
    obtain ⟨w, hw⟩ := hv (eG.hom z)
    obtain ⟨w', hw'⟩ := hF.surjective w
    exact ⟨w', hG.injective ((h w').trans (hw' ▸ hw))⟩

end Langlands.Cohomology.ArtinComparison
