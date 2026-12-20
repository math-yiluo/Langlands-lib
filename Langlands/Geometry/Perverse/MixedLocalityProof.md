# Local mixedness and duality on a dense open

The theorem `mixedLocality` proves
[`MixedLocalityStatement`](MixedLocality.md) for a separated scheme $X$
of finite type over a finite field. The proof separates the local test
for a complex from the generic assertion about its Verdier dual.

## Shrinking a neighbourhood

Suppose $K$ is mixed on an open $U$. Any morphism $f:Y\to X$ over the
base field with image in $U$ factors through $U$ when $Y$ is locally of
finite type over the field. Since $X$ is noetherian, $U$ is quasi-compact.
The pullback assertion of [`finiteWeightDetection`](FiniteWeightDetectionProof.md)
therefore applies to $Y\to U$. The comparison for a composite pullback
shows that $f^*K$ is mixed. This is `mixed_of_range_subset`.

To see that complexes mixed near $x$ form a strictly full triangulated
subcategory, take a distinguished triangle whose first and third terms
are mixed on neighbourhoods $U$ and $V$ of $x$. Both remain mixed on
$U\cap V$. Restriction to this intersection is triangulated, so extension
closure of [`WeilMixed`](WeilMixedProof.md) gives mixedness of the middle
term there. Zero, shifts and isomorphisms each require only a single
neighbourhood.

## From local to global

Assume $K$ is mixed near each point. The lemma `mixed_of_near` uses
noetherian induction on closed subsets $C\subseteq X$ to prove that
$g^*K$ is mixed for every closed immersion $g:Y\hookrightarrow X$ with
image in $C$. The weight condition is vacuous for empty $Y$. Otherwise
choose $y\in Y$ and an open $U$ about $g(y)$ where $K$ is mixed. The
restriction to $g^{-1}U$ is mixed by the factorization above.

Give the closed complement in $Y$ its reduced structure. Its image in
$X$ is closed and strictly smaller than $C$, since $g$ is injective
and the image misses $g(y)\in C$. Apply induction to the composite
closed immersion. The criterion for complementary immersions in
`weilMixed` now gives mixedness on $Y$. Taking $C=X$ and $g=1_X$
finishes the proof. Conversely, the whole open $X$ witnesses local
mixedness of a mixed complex at every point.

## Duality at the generic point

Suppose $X$ is integral with generic point $\eta$. The condition that
$D_XK$ is mixed near $\eta$ defines a strictly full triangulated
subcategory. Indeed, pull the local subcategory back along the
triangulated Verdier duality functor from the opposite category and
pass back to the original category. By
[`mixedGeneration`](MixedGenerationProof.md) it suffices to check this
condition on punctually pure sheaves.

For a sheaf $G$ of punctual weight $v$, choose a nonempty smooth
irreducible open $j:V\hookrightarrow X$ on which $G$ is lisse. This
open contains $\eta$ and has constant relative dimension $d$ over the
field. Punctual purity survives restriction. Thus
[`weilPure_of_lisse`](SmoothPurityProof.md) gives the upper bound $-v$
for $D_V((j^*G)[0])$, where $[0]$ denotes placement of the sheaf in
degree zero. The comparison of pullback with this placement and the
open duality isomorphism from
[`mixedFiniteComplement`](MixedFiniteComplementProof.md) transfer this
bound to $j^*D_XG$. This gives the required neighbourhood. The argument
makes no assertion about the dual on the closed complement.
