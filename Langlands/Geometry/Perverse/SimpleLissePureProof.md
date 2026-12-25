# A pure restriction to a dense affine open

`simpleLissePure` proves `SimpleLissePureStatement`, the smooth open
step of the proof of Beilinson–Bernstein–Deligne, *Faisceaux pervers*,
Corollaire 5.3.4, printed p. 136: a simple mixed perverse sheaf is
pure once it is pure on a dense affine open.

## The open

Write $R$ for the canonical Weil realization of $K$. By
`WeilComplex.isMixedOfWeightsAtMost_iff`, its ordinary cohomology sheaf
$\mathcal H^{-d}R$ in degree $-d$ is mixed of weights at most $w-d$.
Apply `genericLissePurity` to this sheaf on the reduced Noetherian
scheme $X$. This gives a dense open $U$ such that every irreducible lisse
sheaf isomorphic to the restriction of $\mathcal H^{-d}R$ to an open
$V\subseteq U$ is punctually pure of some weight at most $w-d$. Then
`exists_affine_lisse` chooses a nonempty affine open $V\subseteq U$ on
which the restriction of $K$ has lisse cohomology. Let $j\colon Y\to X$
be the open immersion of $V$. It is quasi-compact because $X$ is
Noetherian, and $Y$ is irreducible, as a nonempty open of an irreducible
space. Its image is dense for the same reason. $Y$ is smooth of the same
relative dimension $d$ over $k$, and it is separated and of finite type.

## Simplicity of the restriction

The private lemma `restrictIsSimple` takes the restriction functor
on hearts and the intermediate extension from `openIntermediate`. It
also uses the simplicity criterion of `IsIntermediateExtension`. For a
simple $K$, the criterion asks that $j^*K$ be nonzero, and it then gives
`NoBoundary` together with simplicity of $j^*K$. The restriction is
nonzero by `lisseBoundary`. That result says that $K$ has no nonzero
map from an object killed by restriction. If $j^*K$ were zero, the
identity of $K$ would be such a map, so it would be zero. This contradicts
the simplicity of $K$.

## Purity of the restriction

The private lemma `pureOnRestriction` applies `simpleLisseRealization`
to the simple perverse sheaf $j^*K$ with lisse cohomology on the smooth
affine irreducible $Y$. It gives that the Weil realization of $j^*K$
has a single nonzero cohomology sheaf, in degree $-d$, and that this
sheaf is irreducible and lisse. The isomorphisms
`weilRealizationUpperStarIso` and `WeilComplex.homologySheafUpperStarIso`
identify it with the restriction of $\mathcal H^{-d}R$ to $V$. By the
choice of $U$, it is punctually pure of some weight $a\leq w-d$.

The private lemma `pureOfSingleDegree` concludes. A Weil complex
whose only nonzero cohomology sheaf is in degree $b$ satisfies both
truncation bounds at $b$. So
`WeilComplex.nonempty_iso_shift_toComplex_homologySheaf` identifies it
with that sheaf placed in degree $b$. `weilPure_of_lisse` (smooth duality)
makes a punctually pure lisse sheaf on a smooth scheme pure of the same
weight as a complex in degree $0$. `weilPure_shift_iff` then gives weight
$a-b$ for the complex. With $b=-d$, the weight $v=a+d$ satisfies
$v\leq w$. This is the arithmetic purity of $j^*K$ that the statement asks
for.
