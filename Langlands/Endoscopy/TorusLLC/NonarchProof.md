# Local Langlands correspondence for tori over nonarchimedean local fields

`nonarchTorusLLC` proves [the nonarchimedean statement](Statement.md).
For every characteristic-zero nonarchimedean local field $F$ and every
geometric reciprocity family $r$, there is a unique correspondence for
all tori over $F$ satisfying the [ordinary, naturality and induced-torus
laws](Basic.md). The Weil group uses the algebraic closure of $F$.

## Construction

First give $F$ its presentation as a finite extension of $\mathbb Q_p$
with the canonical topology. Use the [constructed geometric reciprocity
family](NonarchReciprocity.md). For each torus $T$, the [p-adic ordinary
correspondence](PadicOrdinary.md) uses a finite Galois splitting field
$L$ and a section of $W_F\to\operatorname{Gal}(L/F)$. The [Tate class
of the section cocycle](PadicTate.md) allows the [finite matching
construction](FiniteMatch.md) to associate a unique abstract character
of $T(F)$ to each ordinary cocycle. The cocharacter norms test continuity
by [openness of the norm](FiniteNormTopology.md). The [ordinary
construction](FiniteOrdinary.md) gives a surjective homomorphism with
conjugacy classes as fibres and the boundedness criterion for unitary
characters.

The [transfer comparison](PadicTransfer.md) identifies the characters
obtained at nested splitting fields. Passing to a compositum gives
matching for every splitting field and section. The resulting family
`padicCorrespondence` satisfies [naturality](PadicNatural.md) by comparing
both tori at one field and section.

## Induced tori

Take a finite $E/F$ inside the algebraic closure and let
$T=\operatorname{Res}_{E/F}\mathbb G_m$. In `padicCorrespondence_induced`
choose $L$ to be the normal closure of the compositum of $E$ and a finite
Galois splitting field of $T$. Then $L$ splits $T$ and $W_L\le W_E$,
even when $E/F$ is nonnormal. The kernel of the quotient restricted to
$W_E$ is $W_L$ viewed inside $W_E$.

For $w\in W_E$, the [identity coordinate calculation](InducedSection.md)
reduces the cocycle value on the identity cocharacter to the matched
character evaluated on a unit of $E$, provided its image in the
geometric units equals the transfer at $w$. The [transfer square](PadicTransfer.md)
for the constructed reciprocity family gives precisely this equality for
$r_E(w)$. This proves the required normalization for every finite $E$.

## Uniqueness and the local field structure

`padic_torusLLC` identifies any given geometric family with the constructed
one by `IsGeometricReciprocity.unique`. For this family
`isWeilReciprocity_padic` supplies the Weil reciprocity property used in
[uniqueness](Uniqueness.md) via `normalized_nonarch_eq`. Finally the
p-adic presentation of a characteristic-zero local field has the same
topological data as its canonical realization by
`PadicField.TopologicalData.eq_of_same_padicField`. Rewriting these data
transports the result to the given field, including its Weil projection
and the topology on rational points.
