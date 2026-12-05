import Langlands.Shimura.LevelRelativeCohomologyPresheaf

/-! # Morphisms out of direct sums of module-valued presheaves

See `DirectSumPresheafMaps.md`.
-/

noncomputable section

open CategoryTheory
open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura

universe uC vC uI uM

variable {C : Type uC} [Category.{vC} C] {ι : Type uI}

/-- The pointwise direct sum of natural isomorphisms of module-valued functors. -/
def directSumPresheafIso {F G : ι → C ⥤ ModuleCat.{uM} ℂ}
    (η : ∀ i, F i ≅ G i) : directSumPresheaf F ≅ directSumPresheaf G :=
  NatIso.ofComponents (fun X => (DirectSum.congrLinearEquiv
    (fun i => ((η i).app X).toLinearEquiv)).toModuleIso) (by
    intro X Y f
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    ext x
    change (DirectSum.lmap fun j => ((η j).hom.app Y).hom)
        ((DirectSum.lmap fun j => ((F j).map f).hom)
          (DirectSum.lof ℂ ι (fun j => (F j).obj X) i x)) =
      (DirectSum.lmap fun j => ((G j).map f).hom)
        ((DirectSum.lmap fun j => ((η j).hom.app X).hom)
          (DirectSum.lof ℂ ι (fun j => (F j).obj X) i x))
    simp only [DirectSum.lmap_lof]
    exact congrArg (DirectSum.lof ℂ ι (fun j => (G j).obj Y) i)
      (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((η i).hom.naturality f)) x))

/-- Assemble natural transformations from the summands into a single natural transformation out
of their pointwise direct sum. -/
def directSumPresheafDesc {F : ι → C ⥤ ModuleCat.{max uI uM} ℂ}
    {H : C ⥤ ModuleCat.{max uI uM} ℂ}
    (η : ∀ i, F i ⟶ H) : directSumPresheaf F ⟶ H where
  app X := ModuleCat.ofHom (DirectSum.toModule ℂ ι (H.obj X) fun i => ((η i).app X).hom)
  naturality X Y f := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro i
    ext x
    change (DirectSum.toModule ℂ ι (H.obj Y) fun j => ((η j).app Y).hom)
        ((DirectSum.lmap fun j => ((F j).map f).hom)
          (DirectSum.lof ℂ ι (fun j => (F j).obj X) i x)) =
      (H.map f).hom ((DirectSum.toModule ℂ ι (H.obj X) fun j => ((η j).app X).hom)
        (DirectSum.lof ℂ ι (fun j => (F j).obj X) i x))
    simp only [DirectSum.lmap_lof, DirectSum.toModule_lof]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ((η i).naturality f)) x

end Langlands.Shimura
