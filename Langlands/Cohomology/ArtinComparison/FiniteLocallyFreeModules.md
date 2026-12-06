# Finite locally free sheaves of modules

`IsFiniteLocallyFreeModule M` says that a sheaf of modules `M` over a sheaf of rings `S` on the site of opens of a space `X` is locally free of finite rank: every point has an open neighborhood `U` and a natural number `d` with an isomorphism from the free sheaf on `Fin d` to the restriction `M.over U`. This is the usual notion of a locally free sheaf whose ranks are finite (Hartshorne, *Algebraic Geometry*, II §5), written with Mathlib's `SheafOfModules.free` and `SheafOfModules.over`. The rank may vary from point to point. `IsFiniteLocallyFreeModule.of_iso` transports the property along an isomorphism.

## Local presentations

On a site `J` with the instances `HasSheafify J AddCommGrpCat.{0}` and `J.WEqualsLocallyBijective AddCommGrpCat.{0}` (the second says that a morphism of presheaves of abelian groups becomes an isomorphism after sheafification exactly when it is locally injective and locally surjective), `presentationOfFreeIso b` turns an isomorphism `b : free (Fin d) ≅ M` into a `SheafOfModules.Presentation` of `M`. Its generators are the `d` free generators sent through `b`, and it has no relations: `M` is the cokernel of the zero map from `free (Fin 0)`, with `b.hom` as cokernel projection. The instance `presentationOfFreeIso_isFinite` records that both index types are finite. Applying this on the slice site over each trivializing open gives `IsFiniteLocallyFreeModule.isFinitePresentation`: a finite locally free sheaf satisfies Mathlib's `SheafOfModules.IsFinitePresentation`, with quasicoherent data indexed by the points of `X`.

## Analytic algebras

`IsAnalyticAlgebraFrame.nonempty_freeIso` turns a frame `a : Fin d → A(V)` of an analytic algebra into an isomorphism from the free sheaf on `Fin d` to the restriction of `analyticAlgebraModule s` to `V`. The restrictions of the frame vectors are compatible sections on the slice site, so they define a morphism `v` from the free sheaf. On each object `W` of the slice, `freeSectionsBasis` gives a basis of the free sheaf's sections, and `v` sends it to the restricted frame. Composed with the coordinate equivalence of that basis, `v` evaluated on `W` is the linear-combination map `analyticSectionLinearCombination`, which is bijective by the frame hypothesis. The componentwise linear equivalences form an isomorphism of presheaves of modules, hence of sheaves.

`isFiniteLocallyFreeAnalyticAlgebra_iff_module` states that `IsFiniteLocallyFreeAnalyticAlgebra s` is equivalent to `IsFiniteLocallyFreeModule (analyticAlgebraModule s)`. The forward direction uses the previous theorem. The converse evaluates a local free trivialization on its open, using `analyticFrameOfFree` and `isAnalyticAlgebraFrame_analyticFrameOfFree`.

## Affine trivializations on schemes

`IsFiniteLocallyFreeModule.exists_affine_trivialization` shows that for a sheaf of modules on a scheme, the trivializing open at a point can be taken affine. Affine opens form a basis, so some affine open `U` contains the point inside a trivializing open `V`. Restriction from the slice over `V` to the slice over `U` is the functor `overMap`, a left adjoint, so it preserves coproducts. By `mapFreeIso` and `overMapUnitIso` it carries the free sheaf on `Fin d` to the free sheaf on `Fin d`, and `overFunctorMap` identifies the restriction of `M.over V` with `M.over U`.

`nonempty_algebraicFrameAtlas_of_finiteLocallyFree` gives an `AlgebraicFrameAtlas s` whenever the module underlying `s` is isomorphic to the analytification of a finite locally free module `F` on the underlying scheme. It applies `algebraicFrameAtlas_of_analytification` to affine trivializations chosen at every point, which cover the scheme.
