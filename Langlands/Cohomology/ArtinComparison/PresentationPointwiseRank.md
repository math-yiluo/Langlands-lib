# Pointwise rank of a presentation matrix of a free module

Module `Langlands.Cohomology.ArtinComparison.PresentationPointwiseRank`, namespace
`Langlands.Cohomology.ArtinComparison`. It computes the pointwise rank of a presentation matrix
of a free sheaf of modules by testing against a module of functions. The argument is internal to
the Library: it replaces the fibre or stalk computation that one would do on paper.

## Setting

Let `S` be a sheaf of rings on a site and `N` a sheaf of `S`-modules. Let `ev` be an additive
bijection from morphisms `unit S ⟶ N` to all functions `Y → ℂ`. Assume an endomorphism `e` of
the unit acts through multiplication by a function `val e`, meaning
`ev (e ≫ s) = val e * ev s`. In the application `N` is the sheaf of all functions on an open set
of complex points, and `val e` is the holomorphic function by which `e` multiplies.
`ev_ιFree_freeMat_comp` evaluates composites `ιFree i ≫ freeMat Θ ≫ g` in these terms.

## Main result

`rank_add_eq_card_of_freeIso`: let `free K ⟶ free I ⟶ M` be a cokernel presentation with matrix
`Φ`, and suppose `M ≅ free (Fin d)`. Then for every `y : Y` the complex matrix
`(val (Φ i k) y)` has rank `r` with `r + d = |I|`.

Proof. Let `Ψ` be the matrix of the composite of the cokernel map with the inverse
trivialization `free I ⟶ M ≅ free (Fin d)`.

1. `freeMat Φ ≫ freeMat Ψ = 0`, so `Ψ Φ = 0`. Evaluating at `y`, the rows of `Ψ(y)` lie in the
   left kernel `L(y)` of `Φ(y)`.
2. Morphisms `free (Fin d) ⟶ N` killed by `freeMat Ψ` vanish, because the cokernel map is an
   epimorphism. Test this on a family of delta functions at `y`: the rows of `Ψ(y)` are
   linearly independent.
3. Morphisms `free I ⟶ N` killed by `freeMat Φ` factor through `freeMat Ψ`, by the cokernel
   property. Test this on delta functions at `y`: every vector of `L(y)` is a combination of
   the rows of `Ψ(y)`.

So `L(y)` has dimension `d`. Since `L(y)` is the kernel of the transpose of `Φ(y)`,
rank–nullity gives `rank Φ(y) + d = |I|`.
