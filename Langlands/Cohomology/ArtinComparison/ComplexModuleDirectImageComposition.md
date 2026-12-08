# The direct-image comparison along a composite

For morphisms `f : X ⟶ Y` and `g : Y ⟶ Z` of schemes over `Spec ℂ`, this module expresses
`complexModuleDirectImageComparison (f ≫ g)` through the comparisons for `f` and for `g`.
It then derives the invertibility criterion used to reduce comparison statements to the
two factors of a factorization.

## Category theory of mates

`mateEquiv_symm_comp_whiskerRight` says that changing the bottom functor of a square of
right adjoints by a natural transformation `e : H ⟶ H'` changes the mate by whiskering `e`
on the left. `mateEquiv_symm_vComp_comp` combines this with Mathlib's `mateEquiv_vcomp`.
For three adjunctions, two squares `α` and `β` of right adjoints, and `e : H₁ ⋙ H₂ ⟶ K`,
the mate of `(α ≫ᵥ β) ≫ whiskerRight e R₃` is the horizontal composite of the mates of `α`
and `β`, followed by `whiskerLeft L₁ e`.

## The comparison as a mate

The module `ComplexModuleMorphisms` defines `complexModuleDirectImageComparison f` as the
mate of an isomorphism `R_X ⋙ f_* ≅ fᵃⁿ_* ⋙ R_Y`. Here `R_X` and `R_Y` are the direct images
from complex points to scheme points, and `fᵃⁿ_* = complexModulePushforward f`. That
isomorphism and the preimage isomorphism of opens it uses are private there. This module
reconstructs them publicly as `complexPointSchemePreimageIso` and
`complexModuleDirectImageSquareIso`, with the same definitions.
`complexModuleDirectImageComparison_eq_mate` records that the comparison is the mate of
`complexModuleDirectImageSquareIso f`; it holds by definition.

## The composite

`complexPointMap_comp` is functoriality of complex points. `complexModulePushforwardComp`
identifies `fᵃⁿ_* ⋙ gᵃⁿ_*` with `(f ≫ g)ᵃⁿ_*`, using `complexPointMapCompPreimageIso`, the
equality of the opens `(g ∘ f)⁻¹ V` and `f⁻¹ (g⁻¹ V)` of complex points. On sections, both
`complexModuleDirectImageSquareIso` and `complexModulePushforwardComp` are restrictions along
equalities of opens (`complexModuleDirectImageSquareIso_hom_app_val_app`,
`complexModulePushforwardComp_hom_app_val_app`).

`complexModuleDirectImageSquareIso_comp` states that the square for `f ≫ g` is the vertical
composite of the squares for `f` and `g`, followed by `complexModulePushforwardComp f g`
whiskered by `R_Z`. The proof compares sections. Each side restricts a section along a
chain of equalities of opens, and the composite restrictions agree by functoriality of
the restriction maps.

Applying `mateEquiv_symm_vComp_comp` gives `complexModuleDirectImageComparison_comp`:

  `comparison (f ≫ g) = (comparison f ≫ₕ comparison g) ≫ whiskerLeft (complexModuleAnalytification X) (complexModulePushforwardComp f g).hom`.

At an algebraic module `F` on `X`, the component of the right side is the composite of three
maps. The first is the component of the comparison for `g` at `f_* F`. The second is `gᵃⁿ_*`
applied to the component of the comparison for `f` at `F`. The third is the component of
`complexModulePushforwardComp f g`. Hence
`isIso_complexModuleDirectImageComparison_comp_app`: if the comparison for `f` is invertible
at `F` and the comparison for `g` is invertible at `f_* F`, then the comparison for `f ≫ g`
is invertible at `F`.

This is the degree-zero form of the compatibility of the base-change maps (4.1.1) of
SGA 1, Exposé XII, §4.1, with composition of morphisms, which is implicit in the reduction
steps of the proof of Théorème 4.2 there (printed pp. 247–248, PDF pp. 263–264).
A. Grothendieck et al., *Revêtements étales et groupe fondamental*, SGA 1. Literature ID
`sga1-arxiv-math-0206203v2`.
