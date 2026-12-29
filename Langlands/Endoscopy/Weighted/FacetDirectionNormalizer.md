# Detecting the split torus normalizer on invariant directions

Let $C$ be a chart realizing $t$, with a maximal split torus contained
geometrically in the chart torus (`Chart.MaxApartment`). An invariant
integral direction is a homomorphism $l:X\to\mathbb Z$ unchanged by every
weight map of $t$. For $s\in (F^{\mathrm{sep}})^\times$ write $a_l(s)$
for the geometric torus point with values $s^{l(\chi)}$ on all
$\chi\in X$.

`Chart.ConjugatesDirections C t g` means that for each invariant $l$ there
is an invariant $l'$ such that conjugation by the rational point $g$ takes
$a_l(s)$ to $a_{l'}(s)$ for all $s$. The Lean condition quantifies over
torus points with the indicated character values.
`Chart.normalizesSplitTorus_of_directions` proves that if $g$ and $g^{-1}$
both satisfy this condition then `C.NormalizesSplitTorus g`.
Conversely, `Chart.NormalizesSplitTorus.conjugatesDirections` gives
the condition for $g$, and `Chart.NormalizesSplitTorus.inv` lets one apply
the same result to $g^{-1}$.
This is an internal criterion for the [normalizer used in transfer](FacetNormalizerTransfer.md).

## From the normalizer to the directions

Let $a:T\to G$ witness the normalizer condition. The same witness works
for the inverse because the normalizer is a subgroup. Over the infinite
field $F$, [normalization on rational points](../../GroupScheme/Rational/NormalizerPointsInfiniteFieldProof.md)
gives a [torus automorphism](../../GroupScheme/Rational/TorusNormalizer.md)
$\sigma$ with $a\circ\sigma=\operatorname{Int}(g)\circ a$.

By [descent](FacetApartmentDescent.md) an invariant $l$ is the weight of
an apartment cocharacter. By [maximality of the split torus](FacetSplitFlat.md)
we can take this cocharacter to be $a\circ\nu$ for some $\nu$ of $T$.
The composite $a\circ\sigma\circ\nu$ also lies in the apartment, so its
weight $l'$ is invariant. At each geometric parameter $s$, the prescribed
character values identify the two points with the evaluations of the
respective cocharacters, since [characters separate points](FacetSplitAutomorphisms.md).
The identity defining $\sigma$ now gives the desired conjugation equality.

## From the directions to the normalizer

Take a maximal split torus $a:T\to G$ as in `Chart.MaxApartment`.
For each rational cocharacter $\mu$ of $T$, its composite with $a$ lies
in the chart apartment by [restriction of characters](FacetSplitTorusFactor.md).
Its integral pairing $l$ is [invariant under transport](FacetChartDirection.md).
The hypothesis on $g$ supplies $l'$. By [descent of invariant
directions](FacetApartmentDescent.md) this pairing represents a rational
cocharacter $\psi$ in the chart apartment. Such a cocharacter
[commutes with $T$](FacetSplitFlat.md) and therefore factors through $T$
by maximality.

At any rational parameter of $\mathbb G_m$, extend the two values to the
separable closure. The defining property of a cocharacter in the apartment
gives precisely the powers in `ConjugatesDirections`. Hence conjugating the
value of $a\circ\mu$ gives the value of $\psi$, also over $F$ by injectivity
of scalar extension. This proves `ConjugatesDirections.cocharacter_mem`.

The preimage of $a(T(F))$ under $x\mapsto g a(x)g^{-1}$ is a subgroup of
$T(F)$ containing every cocharacter value. Since [such values generate the
rational points of a split torus](../../GroupScheme/Torus/SplitCocharacterGeneration.md),
this proves `ConjugatesDirections.conjugate_mem`. Applying the same inclusion
to $g^{-1}$ gives equality under conjugation, as required.
