# Exactness of the Čech complex of a convex open cover

This file defines the ordered Čech complex with constant coefficients of a family of sets
and states that it is exact, after augmentation, for a family of open convex subsets of a
finite-dimensional real normed space whose union is convex. It states the exactness and
does not prove it.

## Definitions

Let `U : S → Set X` be a family of subsets of a type `X`, indexed by an arbitrary type `S`.

* `CechSimplex U p` is the type of ordered `p`-simplices of the nerve of `U`: functions
  `σ : Fin (p + 1) → S`, written `(s₀, …, s_p)`, such that `U s₀ ∩ … ∩ U s_p` is nonempty.
  The indices are ordered and may repeat; for example `(s, s)` is a `1`-simplex as soon as
  `U s` is nonempty. Tuples whose sets have empty intersection are not simplices.
* `CechSimplex.face σ j`, for a `(p + 1)`-simplex `σ` and `j : Fin (p + 2)`, is the
  `p`-simplex `(s₀, …, ŝ_j, …, s_{p+1})` obtained by omitting the vertex `j`
  (`σ ∘ Fin.succAbove j`). Its intersection contains that of `σ`, so it is again a simplex.
* `cechDifferential U W p` sends a `p`-cochain `c : CechSimplex U p → W`, with values in an
  additive commutative group `W`, to the `(p + 1)`-cochain
  `(δ c)(s₀, …, s_{p+1}) = ∑ⱼ (-1)ʲ c(s₀, …, ŝ_j, …, s_{p+1})`, the sum over
  `j = 0, …, p + 1`, with the sign acting as an integer multiple.

The cochains are arbitrary functions on the simplices (no finiteness of support), and
`δ ∘ δ = 0` by the usual cancellation of the double faces. In degree `0`,
`(δ c)(s₀, s₁) = c(s₁) − c(s₀)`.

## The statement

`ConvexCoverCechExactStatement` (universe parameters `u` for the space, `v` for the index
type, `w` for the coefficients) says: let `E` be a finite-dimensional real normed space, `S`
any type and `U : S → Set E` a family such that every `U s` is open and convex and the union
`⋃ s, U s` is convex. Let `W` be a finite-dimensional real vector space. Then

1. every `0`-cochain `c` with `δ c = 0` is constant: there is `x : W` with `c σ = x` for
   every `0`-simplex `σ`;
2. for every `p`, every `(p + 1)`-cochain `c` with `δ c = 0` is `δ b` for some `p`-cochain
   `b`.

Together these say that the augmented complex `W → C⁰ → C¹ → ⋯`, whose first map sends `x` to
the constant cochain `x`, is exact at every `Cᵖ`. Nothing is asserted about the first map
itself. If the union is nonempty, some `U s` is nonempty, `(s)` is a `0`-simplex, and the
first map is injective (evaluate at that vertex). If the union is empty, there are no
simplices, every `Cᵖ` has a single element, and the first map is injective exactly when `W`
is the zero space. No local finiteness of the family is assumed, the index type is arbitrary,
and sets may be empty or repeated.

## Source and derivation

The statement is derived from the nerve theorem. A. Hatcher, *Algebraic Topology*
(registered source `hatcher-2002-algebraic-topology-online-2022`), Corollary 4G.3, printed
p. 459 (PDF p. 468), states: if `𝒰` is an open cover of a paracompact space `X` such that
every nonempty intersection of finitely many sets in `𝒰` is contractible, then `X` is
homotopy equivalent to the nerve `N𝒰`. The nerve, recalled on that page from the end of
Hatcher §3.3 (printed p. 256, PDF p. 265), is the simplicial complex whose `k`-simplices are
the nonempty `(k + 1)`-fold intersections of sets in the cover; the proof of Proposition 4G.2
on the same page indexes these intersections by sets of `k + 1` distinct indices.

Let `X = ⋃ s, U s`.

*The union is empty.* Then every `U s` is empty, there are no simplices in any degree, every
cochain group `Cᵖ` has a single element, and conclusions 1 and 2 hold trivially (in
conclusion 1 take `x = 0`).

*The union is nonempty.* Let `S' = {s | (U s).Nonempty}`; the nonempty members `U s`,
`s ∈ S'`, form an open cover of `X` indexed by `S'`, in which distinct indices are distinct
vertices even when their sets coincide. A tuple of indices is a simplex of `CechSimplex U p`
exactly when all its indices lie in `S'` and their sets have a common point, so the ordered
Čech complex of `U` is that of this indexed cover. `X` is an open subset of a
finite-dimensional normed space, hence metrizable and paracompact; it is nonempty and convex,
hence contractible. A nonempty intersection of finitely many `U s` is convex, hence
contractible. Corollary 4G.3 therefore makes `X` homotopy equivalent to the nerve of the
cover `(U s)_{s ∈ S'}`, so the nerve is contractible, and its simplicial cohomology with
coefficients in `W` is `W` in degree `0` and vanishes in positive degrees. The ordered
cochain complex above, whose simplices allow repeated and permuted vertices, computes the
same cohomology as the simplicial cochains of the nerve (the ordered and the alternating
cochain complexes of a simplicial complex are chain homotopy equivalent). This gives
conclusions 1 and 2.

The hypotheses also fit the de Rham route, again for a nonempty union. On every nonempty
finite intersection `U s₀ ∩ ⋯ ∩ U s_p`, a convex open set, a smooth closed form of positive
degree is exact (the Poincaré lemma for convex open sets, proved in the Library as
`Langlands.Analysis.exists_primitive_of_convex` for convex open sets containing `0`, after
translating a point of the intersection to the origin), and a smooth function with zero
derivative is constant. The union admits smooth partitions of unity subordinate to the
cover. The Čech–de Rham double complex of the cover then identifies the cohomology of the
ordered Čech complex with the de Rham cohomology of the nonempty convex union, which is that
of a point. For an empty union the de Rham groups all vanish and the comparison with a point
fails; that case is the trivial one treated above.
