# The sheafified singular cochains resolve the constant sheaf

`SingularCochainSheafResolutionStatement` says that for every strongly locally contractible space
`X : TopCat.{u}` (Mathlib's `StronglyLocallyContractibleSpace`: each point has a neighborhood basis
of contractible subsets, which need not be open), every commutative ring `R : Type u` and every
`R`-module `M`, the augmentation

`augmentation R M X : (constant sheaf of M)[0] ⟶ sheafComplex R M X`

is a quasi-isomorphism of cochain complexes of sheaves of `R`-modules on `X`. The objects are
defined in `Langlands.Cohomology.SingularCochainSheaf.Basic`: `sheafComplex R M X` is the degreewise
sheafification of the complex of presheaves `U ↦ complex R M U` of `M`-valued singular cochains,
and the augmentation sends `M` to the constant `0`-cochains.

This is steps (i)–(ii) of the classical comparison, Petersen, *A remark on singular cohomology and
sheaf cohomology* (arXiv:2102.06927v3), §1.4 and §1.5 (PDF pp. 1–2). The unit from the constant
presheaf to the presheaf of singular cochains is a quasi-isomorphism on stalks exactly when `X` is
cohomologically locally connected, and sheafification preserves stalks. A strongly locally
contractible space is cohomologically locally connected. Let `x ∈ U` with `U` open, take a
contractible neighborhood `N ⊆ U` of `x`, and let `V` be the interior of `N`. The restriction
from the cochains of `U` to those of `V` factors through the cochains of `N`. These have the
cohomology of a point, so every positive-degree class on `U` dies on `V`, and every
degree-zero class on `U` restricts on `V` to a constant function. Quasi-isomorphisms of
complexes of sheaves on a topological space can be detected on stalks.
