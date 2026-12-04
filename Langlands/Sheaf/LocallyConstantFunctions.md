# The module sheaf of locally constant functions

For a topological space `X : TopCat.{u}`, a commutative ring `R` and an `R`-module `M`,
`LocallyConstantFunctions.presheaf X R M` assigns to an open set `U` the module
`LocallyConstant U M` of locally constant functions `U → M`, with restriction by composition
with the inclusion of a smaller open set (`openInclusion`). No topology on `M` is used.

`forgetIso` identifies the underlying presheaf of sets with Mathlib's subpresheaf of functions
cut out by the local predicate `Equivariant.LocallyConstantSheaf.localPredicate X M` (local
constancy). That presheaf is a sheaf, and Mathlib's criterion
`TopCat.Presheaf.isSheaf_iff_isSheaf_comp` for the forgetful functor of `ModuleCat` gives
`isSheaf`; `sheaf X R M` is the resulting module sheaf.

For a continuous map `f : Y ⟶ X`, `comapHom R M f` is the morphism from `sheaf X R M` to the
direct image of `sheaf Y R M`: a locally constant function on `U` goes to its composite with
`f` on `f⁻¹ U` (`preimageMap`, `comapHom_app_apply`).
