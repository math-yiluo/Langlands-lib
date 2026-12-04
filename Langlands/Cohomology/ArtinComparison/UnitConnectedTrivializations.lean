import Langlands.Cohomology.ArtinComparison.ClassicalBaseChange
import Langlands.Cohomology.ArtinComparison.Unit
import Langlands.Topology.ConstantModuleSheaf
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf

/-! # The comparison unit on analytically connected trivializations -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtalePullback (restriction siteMap)

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R

private def evaluationRestrictionIso (V : X.left.Etale) :
    (sheafSections X.left.smallEtaleTopology Mod).obj (op V) ≅
      restriction V.hom Mod ⋙
        (sheafSections V.left.smallEtaleTopology Mod).obj (op (identityEtaleObject V.left)) := by
  let e : (siteMap V.hom).obj (identityEtaleObject V.left) ≅ V :=
    MorphismProperty.Over.isoMk (Iso.refl _) (by
      simp [identityEtaleObject]
      exact (Category.id_comp _).symm)
  exact (sheafSections X.left.smallEtaleTopology Mod).mapIso e.op

private abbrev constantSection {S : Scheme.{0}} (M : Mod) (V : S.Etale) :
    M ⟶ ((constantSheaf S.smallEtaleTopology Mod).obj M).obj.obj (op V) :=
  (toSheafify S.smallEtaleTopology ((Functor.const S.Etaleᵒᵖ).obj M)).app (op V)

private theorem mono_constantSection {S : Scheme.{0}} (M : Mod) (V : S.Etale)
    (p : S.smallEtaleTopology.Point.{0}) (v : p.fiber.obj V) : Mono (constantSection R M V) := by
  let P := (Functor.const S.Etaleᵒᵖ).obj M
  let f := toSheafify S.smallEtaleTopology P
  have : IsIso (p.presheafFiber.map f) := inferInstance
  have h : constantSection R M V ≫ p.toPresheafFiber V v _ ≫
      inv (p.presheafFiber.map f) ≫ (p.presheafFiberConstIso M).hom = 𝟙 M := by
    change f.app (op V) ≫ p.toPresheafFiber V v (sheafify S.smallEtaleTopology P) ≫
      inv (p.presheafFiber.map f) ≫ (p.presheafFiberConstIso M).hom = 𝟙 M
    rw [← p.toPresheafFiber_naturality_assoc f V v, IsIso.hom_inv_id_assoc,
      p.toPresheafFiber_presheafFiberConstIso_hom]
  exact mono_of_mono_fac h

/-- Finite constant coefficients on an analytically connected étale object give
surjectivity on sections of the classical unit over that object. -/
theorem unit_app_surjective_of_connected_trivialization (V : X.left.Etale)
    [ConnectedSpace ((classicalSiteMap X).obj V).left]
    (x : complexPoints X) (v : (complexEtalePoint X x).fiber.obj V)
    (F : ModuleSheaf X.left R) (M : Mod) [Finite M]
    (e : (restriction V.hom Mod).obj F ≅ (constantSheaf V.left.smallEtaleTopology Mod).obj M) :
    Function.Surjective (unitOnSections X R F V) := by
  let V' := ((complexEtaleOver X).obj V).left
  let G := (inverseImage X R).obj F
  let S := ((classicalSiteMap X).obj V).left
  have : LocallyOfFiniteType V'.hom := inferInstanceAs (LocallyOfFiniteType (V.hom ≫ X.hom))
  let η := (adjunction X R).unit.app F
  let a := unitOnSections X R F V
  let Γ := Langlands.Sheaf.CompactSupport.globalSections (X := S) (R := R)
  let w := Scheme.pointSmallEtale (show Spec (.of ℂ) ⟶ V.left from v.left)
  let v' : w.fiber.obj (identityEtaleObject V.left) := Over.homMk v.left (Category.comp_id _)
  let ev := (sheafSections V.left.smallEtaleTopology Mod).obj (op (identityEtaleObject V.left))
  let d := constantSection R M (identityEtaleObject V.left)
  let k := d ≫ (ev.mapIso e).inv ≫ (evaluationRestrictionIso X R V).inv.app F
  have : Mono d := mono_constantSection R M _ w v'
  have : Mono k := by dsimp only [k]; infer_instance
  have : Mono η.hom := (sheafToPresheaf _ _).map_mono η
  have : Mono a := show Mono (η.hom.app (op V)) from inferInstance
  let e' : (restrictToEtaleObject X R V).obj G ≅
      (constantSheaf (Opens.grothendieckTopology S) Mod).obj M :=
    (inverseImageRestrictionIso X V R).app F ≪≫ (inverseImage V' R).mapIso e ≪≫
      (inverseImageConstantSheafIso V' R).app M
  let j := (sectionsOnEtaleObjectIso X R V).app G ≪≫ Γ.mapIso e' ≪≫
    TopCat.connectedConstantSectionsIso S R M
  let h : M ⟶ M := k ≫ a ≫ j.hom
  have : Mono h := by dsimp only [h]; infer_instance
  have hs : Function.Surjective h :=
    Finite.surjective_of_injective ((ModuleCat.mono_iff_injective h).mp inferInstance)
  have : IsIso h := by
    rw [ConcreteCategory.isIso_iff_bijective]
    exact ⟨(ModuleCat.mono_iff_injective h).mp inferInstance, hs⟩
  have : Epi (a ≫ j.hom) := by
    have w : (inv h ≫ k) ≫ (a ≫ j.hom) = 𝟙 M := by
      rw [Category.assoc]
      exact IsIso.inv_hom_id h
    exact epi_of_epi_fac w
  have : Epi a := by
    have w : (a ≫ j.hom) ≫ j.inv = a := by
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [← w]
    infer_instance
  exact (ModuleCat.epi_iff_surjective a).mp this

/-- Every pointed étale neighborhood of every complex point of `X` is refined by a
pointed étale object with connected complex points on which `F` becomes the
constant sheaf of a finite module. -/
def HasConnectedFiniteTrivializations (F : ModuleSheaf X.left R) : Prop :=
  ∀ (x : complexPoints X) (U : X.left.Etale) (z : (complexEtalePoint X x).fiber.obj U),
    ∃ (V : X.left.Etale) (f : V ⟶ U) (v : (complexEtalePoint X x).fiber.obj V) (M : Mod),
      (complexEtalePoint X x).fiber.map f v = z ∧
        ConnectedSpace ((classicalSiteMap X).obj V).left ∧ Finite M ∧
        Nonempty ((restriction V.hom Mod).obj F ≅ (constantSheaf V.left.smallEtaleTopology Mod).obj M)

/-- The unit is invertible when analytically connected trivializations of the finite
coefficients refine all étale neighborhoods of complex points. -/
theorem isIso_unit_of_connected_trivializations (F : ModuleSheaf X.left R)
    (h : HasConnectedFiniteTrivializations X R F) :
    IsIso ((adjunction X R).unit.app F) := by
  apply isIso_unit_of_local_lift X R F
  intro x U z s
  obtain ⟨V, f, v, M, hv, hc, hm, ⟨e⟩⟩ := h x U z
  have := hc
  have := hm
  obtain ⟨t, ht⟩ := unit_app_surjective_of_connected_trivialization X R V x v F M e
    (((inverseImage X R ⋙ directImage X R).obj F).obj.map f.op s)
  exact ⟨V, f, v, t, hv, ht⟩

end Langlands.Cohomology.ArtinComparison
