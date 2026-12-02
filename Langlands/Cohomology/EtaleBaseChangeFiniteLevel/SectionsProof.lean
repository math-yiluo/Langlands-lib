import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.FiniteLevelSchemeDiagram
import Langlands.Cohomology.EtaleBaseChangeFiniteLevel.SectionsComparison
import WeilConjectures.AlgebraicGeometry.Sites.EtaleSectionContinuity
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

noncomputable section

namespace Langlands.Cohomology.EtaleBaseChangeFiniteLevel

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Geometry Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleDerivedSections Langlands.Geometry.EtaleDerivedGlobalPullback
open Langlands.Shimura.Coefficients

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K)) (R : Type u) [CommRing R]
  [Algebra.IsSeparable K L] [QuasiCompact f] [QuasiSeparated f]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 1024 in
/-- Every global section of the inverse image to `X_L` comes from a finite base change,
with the canonical coefficient comparison. -/
theorem exists_levelSection (B : ModuleSheaf X R)
    (s : (sections (geometricScheme (L := L) f) R).obj
      ((inverseImage (geometricProjection (L := L) f) R).obj B)) :
    ∃ (E : IntermediateField K L), FiniteDimensional K E ∧
      ∃ sE : (sections (levelScheme f E) R).obj ((inverseImage (levelProjection f E) R).obj B),
        (sectionsPullbackWithCoefficients (levelMap f E) R
          (levelCoefficientIso f R E B).hom).hom sE = s := by
  let U := finiteLevelEtaleDiagram (L := L) f
  let c := finiteLevelSchemeCone (L := L) f
  let g := geometricProjection (L := L) f
  let G := (liftModuleSheaf R X).obj B
  let W := Scheme.Etale.mk (𝟙 c.pt)
  let e := (sectionsAtIdentity R c.pt).app ((inverseImage g R).obj B)
  let b := (liftInverseImageComparison R g B).hom.app (op W)
  have : IsIso b := inferInstanceAs (IsIso (((sheafSections c.pt.smallEtaleTopology
    AddCommGrpCat.{u + 1}).obj (op W)).map (liftInverseImageComparison R g B)))
  obtain ⟨τ, hτ⟩ := (ConcreteCategory.bijective_of_isIso b).2 (ULift.up (e.hom s))
  let j₀ : (FiniteIntermediateField K L)ᵒᵖ := op ⊥
  have hj₀ : IsTerminal j₀ := isInitialBot.op
  have h₀ : g = c.π.app j₀ ≫ (U.obj j₀).hom := (levelMap_levelProjection f _).symm
  obtain ⟨j, x, hx⟩ := Etale.exists_pullSection_eq_of_isLimit G U c j₀ hj₀ g h₀
    (finiteLevelSchemeConeIsLimit (L := L) f) τ
  let E := j.unop.1
  let x₀ : B.obj.obj (op (U.obj j)) :=
    (show ULift.{u + 1} (B.obj.obj (op (U.obj j))) from x).down
  let sE := (stageSections R (U.obj j) B).hom x₀
  refine ⟨E, j.unop.2, sE, (ConcreteCategory.bijective_of_isIso e.hom).1 ?_⟩
  have h := levelMap_levelProjection f E
  have hw : levelMap f E ≫ (U.obj j).hom = W.hom ≫ g := h.trans (Category.id_comp g).symm
  let a := Etale.homToPullback g (V := W) (U := U.obj j) (levelMap f E) hw
  let y := ((inverseImage g R).obj B).obj.map a.op
    (((inverseImageAdjunction g R).unit.app B).hom.app (op (U.obj j)) x₀)
  have he := stageSections_pullback_apply R (U.obj j) (levelMap f E) g h B x₀
  let σ := Etale.pullSection g G (V := W) (U := U.obj j) (levelMap f E) hw (ULift.up x₀)
  have hβ := liftInverseImageComparison_pullSection_apply R g B (U := U.obj j) (V := W)
    (levelMap f E) hw x₀
  change b.hom σ = ULift.up y at hβ
  have hσ : σ = τ := hx
  have ht : ULift.up y = ULift.up (e.hom s) :=
    hβ.symm.trans ((congrArg (fun z => b z) hσ).trans hτ)
  have hdown : y = e.hom s := congrArg ULift.down ht
  exact he.trans hdown

set_option maxHeartbeats 600000 in
/-- Global sections in the kernel of the pulled-back sheaf map descend inside the kernel. -/
theorem baseChangeSectionsFiniteLevel : BaseChangeSectionsFiniteLevelStatement (L := L) f R := by
  intro B C φ s hs
  let g := geometricProjection (L := L) f
  let F := inverseImage g R ⋙ sections (geometricScheme (L := L) f) R
  let ψ := F.map φ
  let k := PreservesKernel.iso F φ
  let t : F.obj (kernel φ) := k.inv ((ModuleCat.kernelIsoKer ψ).inv ⟨s, hs⟩)
  have ht : F.map (kernel.ι φ) t = s := by
    have hk : (ModuleCat.kernelIsoKer ψ).inv ≫ k.inv ≫ F.map (kernel.ι φ) =
        ModuleCat.ofHom ψ.hom.ker.subtype := calc
      _ = (ModuleCat.kernelIsoKer ψ).inv ≫ kernel.ι ψ :=
        congrArg ((ModuleCat.kernelIsoKer ψ).inv ≫ ·) (PreservesKernel.iso_inv_ι F φ)
      _ = _ := ModuleCat.kernelIsoKer_inv_kernel_ι ψ
    exact ConcreteCategory.congr_hom hk (⟨s, hs⟩ : ψ.hom.ker)
  obtain ⟨E, hE, tE, htE⟩ := exists_levelSection f R (kernel φ) t
  let FE := inverseImage (levelProjection f E) R ⋙ sections (levelScheme f E) R
  let sE := FE.map (kernel.ι φ) tE
  refine ⟨E, hE, sE, ?_, ?_⟩
  · have hcomp := ((inverseImageComp R (levelProjection f E) (levelMap f E)) ≪≫
      inverseImageCongr R (levelMap_levelProjection f E)).hom.naturality (kernel.ι φ)
    have hp := (sectionsPullback (levelMap f E) R).naturality
      ((inverseImage (levelProjection f E) R).map (kernel.ι φ))
    have hnat : FE.map (kernel.ι φ) ≫ sectionsPullbackWithCoefficients (levelMap f E) R
          (levelCoefficientIso f R E B).hom =
        sectionsPullbackWithCoefficients (levelMap f E) R
          (levelCoefficientIso f R E (kernel φ)).hom ≫ F.map (kernel.ι φ) := by
      dsimp only [FE, F, sectionsPullbackWithCoefficients, Functor.comp_map]
      simp only [Category.assoc]
      dsimp only [Functor.comp_map] at hp hcomp
      erw [reassoc_of% hp, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun k => (sectionsPullback (levelMap f E) R).app _ ≫
        (sections (geometricScheme (L := L) f) R).map k) hcomp
    exact (ConcreteCategory.congr_hom hnat tE).trans
      ((congrArg (fun y => F.map (kernel.ι φ) y) htE).trans ht)
  · have hzero : FE.map (kernel.ι φ) ≫ FE.map φ = 0 := by
      rw [← Functor.map_comp, kernel.condition, Functor.map_zero]
    exact ConcreteCategory.congr_hom hzero tE

end Langlands.Cohomology.EtaleBaseChangeFiniteLevel
