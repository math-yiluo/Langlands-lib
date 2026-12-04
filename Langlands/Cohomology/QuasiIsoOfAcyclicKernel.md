# Degreewise surjections of module complexes with acyclic kernel

This module proves a standard consequence of the long exact homology sequence,
for complexes of modules over a ring `R` of any shape `c : ComplexShape ι`. Let
`f : C ⟶ D` be surjective in each degree. If the complex of its degreewise
kernels is exact, then `f` is a quasi-isomorphism.

## Definitions

All declarations are in the namespace `Langlands.Cohomology.AcyclicKernel`.

* `kernelComplex f` is the complex with terms `LinearMap.ker (f.f i)` and
  differentials restricted from `C`. `map_d_apply_eq_zero` shows that the
  differential of `C` preserves the kernels.
* `kernelComplexι f : kernelComplex f ⟶ C` is the inclusion.
* `kernelShortComplex f` is the short complex `kernelComplex f ⟶ C ⟶ D`.

`kernelShortComplex_shortExact` shows that this short complex is short exact when
`f` is surjective in each degree. It is short exact in each degree by
`ModuleCat.shortComplex_shortExact`, and
`HomologicalComplex.shortExact_of_degreewise_shortExact` concludes.

## The quasi-isomorphism

`quasiIso_of_surjective f hsurj hker` states the following. Suppose `f` is
surjective in each degree. Suppose also, for every `j`, that every `x : C.X j` with
`f x = 0` and `d x = 0` (the differential to `c.next j`) is `d y` for some
`y : C.X (c.prev j)` with `f y = 0`. Then `QuasiIso f`.

The hypothesis `hker` says that `kernelComplex f` is exact at every `j`
(`kernelComplex_exactAt`, through `HomologicalComplex.exactAt_iff'` and
`ShortComplex.moduleCat_exact_iff`), so its homology vanishes. In the long exact
sequence of the short exact sequence of complexes:

* `homology_exact₂` at `i` makes `homologyMap f i` a monomorphism;
* if `c.Rel i j` for some `j`, `homology_exact₃` makes it an epimorphism;
* otherwise `HomologicalComplex.epi_homologyMap_of_epi_of_not_rel` makes it an
  epimorphism, since `f.f i` is surjective.

A morphism that is both a monomorphism and an epimorphism in an abelian category is
an isomorphism, so `f` is a quasi-isomorphism in each degree.
