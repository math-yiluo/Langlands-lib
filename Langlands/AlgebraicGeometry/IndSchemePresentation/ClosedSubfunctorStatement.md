# Presentations of closed subfunctors

`Langlands.IndSchemePresentation.ClosedSubfunctorStatement` is a proposition at
universes `u` (the test algebras) and `v` (the values of the functors). This
file states it and does not prove it.

It quantifies over a commutative ring $k$, functors $F, F'$ from commutative
$k$-algebras to `Type v`, and a natural transformation $\alpha : F' \to F$
that is a closed immersion on affine tests in the sense of
`Langlands.IsClosedImmersionOnAffines`. For every presentation $P$ of $F$
(`Langlands.IndSchemePresentation F`, with stages $X_n$ over
$\operatorname{Spec} k$) it asserts that there are

- a presentation $P'$ of $F'$, with stages $X'_n$;
- morphisms $\iota_n : X'_n \to X_n$ over $\operatorname{Spec} k$ whose
  underlying morphisms of schemes are closed immersions;
- the compatibility $\alpha_A(P'.\mathrm{points}_n(y)) =
  P.\mathrm{points}_n(y \circ \iota_n)$ for every $k$-algebra $A$ and every
  $y : \operatorname{Spec} A \to X'_n$ over $\operatorname{Spec} k$;

such that $P'$ has projective stages (`P'.Projective`) whenever $P$ has, and
stages of finite type (`P'.FiniteType`) whenever $P$ has.

The compatibility says that, on points, $\alpha$ is induced by the closed
immersions $\iota_n$. The statement does not list the commutation of the
$\iota_n$ with the transition maps. It follows from the compatibility: both
composites $X'_n \to X_{n+1}$ have the same affine points, because the points
maps of $P$ are injective, and a morphism of schemes is determined by its
restrictions to affine opens.

## Mathematical content

If $\alpha$ is a closed immersion on affine tests, the ideals $I$ attached to
the points of $X_n$ over its affine opens are compatible under localization,
because the ideal representing a closed subfunctor of an affine scheme is
unique. They glue to a quasi-coherent ideal sheaf on $X_n$, and the
corresponding closed subscheme $X'_n$ represents
$F' \times_F X_n$ on affine tests. The transitions $X'_n \to X'_{n+1}$ are
closed immersions because their composites with the closed immersion
$X'_{n+1} \to X_{n+1}$ are. A closed subscheme of a projective scheme is
projective, and a closed subscheme of a scheme of finite type is of finite
type.

## Source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.2, p. 40, Proposition 3.2.1, deduces strict representability of the
affine Springer fibre by an ind-scheme from a closed immersion into the
affine Grassmannian of §3.1, p. 39. The same principle gives the affine
Grassmannian of a reductive group from that of a general linear group. This
proposition records that principle for the sequential presentations of
`Langlands.IndSchemePresentation`, on all affine tests.
