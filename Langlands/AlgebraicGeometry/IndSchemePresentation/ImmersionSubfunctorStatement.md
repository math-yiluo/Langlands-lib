# Presentations of locally closed subfunctors

`Langlands.IndSchemePresentation.ImmersionSubfunctorStatement` is a
proposition at universes `u` (the test algebras) and `v` (the values of the
functors). This file states it and does not prove it.

It quantifies over a Noetherian commutative ring $k$, functors $F, F'$ from
commutative $k$-algebras to `Type v`, and a natural transformation
$\alpha : F' \to F$ that is an immersion on affine tests in the sense of
`Langlands.IsImmersionOnAffines`. For every presentation $P$ of $F$ whose
stages $X_n$ are of finite type over $\operatorname{Spec} k$
(`P.FiniteType`), it asserts that there are

- a presentation $P'$ of $F'$, with stages $X'_n$, whose stages are of finite
  type over $\operatorname{Spec} k$ (`P'.FiniteType`);
- morphisms $\iota_n : X'_n \to X_n$ over $\operatorname{Spec} k$ whose
  underlying morphisms of schemes are immersions (`IsImmersion`);
- the compatibility $\alpha_A(P'.\mathrm{points}_n(y)) =
  P.\mathrm{points}_n(y \circ \iota_n)$ for every $k$-algebra $A$ and every
  $y : \operatorname{Spec} A \to X'_n$ over $\operatorname{Spec} k$.

The transitions of $P'$ are closed immersions, as for every
`Langlands.IndSchemePresentation`; the maps $\iota_n$ themselves need only be
immersions.

## Mathematical content

The locally closed subschemes of the affine opens of $X_n$ given by
`IsImmersionOnAffines` glue to a locally closed subscheme $X'_n$ of $X_n$
representing $F' \times_F X_n$ on affine tests. Since $X'_n$ and
$X'_{n+1} \times_{X_{n+1}} X_n$ represent the same subfunctor of $X_n$, the
transition $X'_n \to X'_{n+1}$ is a base change of the closed immersion
$X_n \to X_{n+1}$, hence a closed immersion. Over a Noetherian ring a scheme
of finite type is Noetherian, so every immersion into $X_n$ is quasi-compact
and $X'_n$ is of finite type. Without a Noetherian hypothesis the open part
need not be quasi-compact, which is why the statement assumes it.

## Source

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.3, pp. 41–42, asserts that the local Picard functor of the smooth
affine group scheme $J_a$ is represented by an ind-scheme; §3.8, pp. 48–49,
does the same for the Néron model $J_a^\flat$, and §8.2 uses the group
schemes $J'_a$. For a smooth affine group scheme $H$ on the disc with a
closed embedding into a general linear group with quasi-affine quotient, the
affine Grassmannian of $H$ is a locally closed subfunctor of that of the
general linear group, so its stages are of finite type but need not be
projective. This proposition records the corresponding principle for the
sequential presentations of `Langlands.IndSchemePresentation`, on all affine
tests.
