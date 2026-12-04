import Mathlib.Topology.Sheaves.LocallySurjective
import Langlands.Cohomology.TopologicalDerivedSections
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Kernels

/-! # Exactness of short complexes of module sheaves on a topological space, locally -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

set_option autoImplicit false

universe u

namespace Langlands.Sheaf.TopologicalLocalExactness

variable {T : TopCat.{u}} {R : Type u} [CommRing R]

/-- Sections over an open set of module sheaves. -/
abbrev sectionsFunctor (V : Opens T) :
    Sheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R) ⥤ ModuleCat.{u} R :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op V)

/-- The kernel inclusion is injective on sections. -/
theorem kernel_ι_app_injective {F G : Sheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)}
    (g : F ⟶ G) (V : Opens T) : Function.Injective ((kernel.ι g).hom.app (op V)) := by
  have : Mono ((sectionsFunctor V).map (kernel.ι g)) := inferInstance
  exact (ModuleCat.mono_iff_injective _).mp this

/-- A section killed by a morphism of sheaves is a section of its kernel. -/
theorem exists_kernel_section {F G : Sheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)}
    (g : F ⟶ G) (V : Opens T) (c : F.obj.obj (op V)) (hc : g.hom.app (op V) c = 0) :
    ∃ t : (kernel g).obj.obj (op V), (kernel.ι g).hom.app (op V) t = c := by
  let E := sectionsFunctor (R := R) V
  let e := PreservesKernel.iso E g
  let k : ModuleCat.of R (LinearMap.ker (E.map g).hom) := ⟨c, hc⟩
  refine ⟨e.inv ((ModuleCat.kernelIsoKer (E.map g)).inv k), ?_⟩
  have h1 : e.inv ≫ E.map (kernel.ι g) = kernel.ι (E.map g) := by
    rw [Iso.inv_comp_eq, PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have h2 := ModuleCat.kernelIsoKer_inv_kernel_ι (E.map g)
  change (e.inv ≫ E.map (kernel.ι g)) ((ModuleCat.kernelIsoKer (E.map g)).inv k) = c
  rw [h1, ← ConcreteCategory.comp_apply, h2]
  rfl

/-- A short complex of module sheaves is exact if and only if every section of the middle
term killed by the second map is, locally, in the image of the first map. -/
theorem exact_iff_locally
    (S : ShortComplex (Sheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R))) :
    S.Exact ↔ ∀ (V : Opens T) (c : S.X₂.obj.obj (op V)), S.g.hom.app (op V) c = 0 →
      ∀ x ∈ V, ∃ (W : Opens T) (hW : W ≤ V), x ∈ W ∧
        ∃ b : S.X₁.obj.obj (op W), S.f.hom.app (op W) b = S.X₂.obj.map (homOfLE hW).op c := by
  rw [ShortComplex.exact_iff_epi_kernel_lift,
    ← Sheaf.isLocallySurjective_iff_epi' (ModuleCat.{u} R)]
  change TopCat.Presheaf.IsLocallySurjective _ ↔ _
  rw [TopCat.Presheaf.isLocallySurjective_iff]
  have hlift (W : Opens T) (b : S.X₁.obj.obj (op W)) :
      (kernel.ι S.g).hom.app (op W) ((kernel.lift S.g S.f S.zero).hom.app (op W) b) =
        S.f.hom.app (op W) b := by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, kernel.lift_ι]
  have hres {V W : Opens T} (hW : W ≤ V) (t : (kernel S.g).obj.obj (op V)) :
      (kernel.ι S.g).hom.app (op W) ((kernel S.g).obj.map (homOfLE hW).op t) =
        S.X₂.obj.map (homOfLE hW).op ((kernel.ι S.g).hom.app (op V) t) :=
    NatTrans.naturality_apply (kernel.ι S.g).hom (homOfLE hW).op t
  constructor
  · intro H V c hc x hx
    obtain ⟨t, rfl⟩ := exists_kernel_section S.g V c hc
    obtain ⟨W, hW, ⟨b, hb⟩, hxW⟩ := H V t x hx
    refine ⟨W, hW, hxW, b, ?_⟩
    rw [← hlift, hb, ← hres hW]
    rfl
  · intro h V t x hx
    have hc : S.g.hom.app (op V) ((kernel.ι S.g).hom.app (op V) t) = 0 := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
        ← ObjectProperty.FullSubcategory.comp_hom, kernel.condition]
      rfl
    obtain ⟨W, hW, hxW, b, hb⟩ := h V _ hc x hx
    refine ⟨W, hW, ⟨b, kernel_ι_app_injective S.g W ?_⟩, hxW⟩
    rw [hlift, hb, ← hres hW]
    rfl

/-- If `ι` is a kernel of `g`, every section killed by `g` is the image of a section under
`ι`. -/
theorem exists_section_of_isLimit_fork
    {A F G : Sheaf (Opens.grothendieckTopology T) (ModuleCat.{u} R)} {ι : A ⟶ F} {g : F ⟶ G}
    (w : ι ≫ g = 0) (hl : IsLimit (KernelFork.ofι ι w)) (V : Opens T) (c : F.obj.obj (op V))
    (hc : g.hom.app (op V) c = 0) : ∃ a : A.obj.obj (op V), ι.hom.app (op V) a = c := by
  obtain ⟨t, rfl⟩ := exists_kernel_section g V c hc
  let e := IsLimit.conePointUniqueUpToIso (kernelIsKernel g) hl
  refine ⟨e.hom.hom.app (op V) t, ?_⟩
  have h : e.hom ≫ ι = kernel.ι g :=
    IsLimit.conePointUniqueUpToIso_hom_comp (kernelIsKernel g) hl WalkingParallelPair.zero
  exact congrArg (fun φ : (kernel g) ⟶ F => φ.hom.app (op V) t) h

end Langlands.Sheaf.TopologicalLocalExactness
