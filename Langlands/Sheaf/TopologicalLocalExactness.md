# Exactness of short complexes of module sheaves, checked on sections

Let `T` be a topological space and `R` a commutative ring. The module sheaves are Mathlib's
`Sheaf (Opens.grothendieckTopology T) (ModuleCat R)`; `sectionsFunctor V` takes sections over
the open set `V`.

- `kernel_ι_app_injective`: the kernel inclusion of a morphism of sheaves is injective on
  sections, since sections over `V` preserve monomorphisms.
- `exists_kernel_section`: a section killed by `g` is the image of a section of `kernel g`.
  Sections over `V` preserve kernels, and `ModuleCat.kernelIsoKer` describes the kernel of a
  linear map.
- `exact_iff_locally`: a short complex `S` is exact if and only if every section `c` of
  `S.X₂` over `V` with `S.g c = 0` is, near each point of `V`, the image under `S.f` of a
  section over a smaller open set. Exactness is equivalent to the epimorphy of
  `kernel.lift S.g S.f`, and on sheaves epimorphisms are the locally surjective morphisms
  (`Sheaf.isLocallySurjective_iff_epi'`). Mathlib's `TopCat.Presheaf.isLocallySurjective_iff`
  states local surjectivity pointwise; the two lemmas above move between sections of the
  kernel and sections of `S.X₂` killed by `S.g`.
- `exists_section_of_isLimit_fork`: if `ι : A ⟶ F` is a kernel of `g`, every section killed by
  `g` is the image of a section of `A`, through the comparison of `A` with `kernel g`.
