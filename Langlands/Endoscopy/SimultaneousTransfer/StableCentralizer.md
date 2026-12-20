# Full centralizers and regularity in a geometric twisted class

These are internal geometric lemmas for the finite transversal in
[StableRepresentativesStatement](Auxiliary.md). They work over an arbitrary
field $F$ with a connected reductive group $J$. Write
$A_p=\operatorname{Int}(p)\circ\varphi$ for the automorphism `adjointAt φ p`.
A [regular model](Source.md) for $p$ gives a geometric Borel pair preserved
by $A_p$ and a commutative group scheme $Z$ representing its fixed subgroup.
Only the neutral component is required to be a torus in that definition.

## The full centralizer

`StableRepresentatives.full_torus` assumes that $\varphi$ becomes inner
over $K=\overline F$. Write $\varphi_K=\operatorname{Int}(t)$, so that
$(A_p)_K=\operatorname{Int}(p_K t)$. The element $n=p_K t$ normalizes the
chosen Borel pair $(B,T)$. The stabilizer assertion in
[`weylBorelSimplyTransitive`](../../GroupScheme/Absolute/WeylBorelSimplyTransitiveProof.md)
says that a normalizer point of $T$ preserving $B$ centralizes $T$.
Consequently the map $T\to J_K$ is fixed by $(A_p)_K$.

The fixed subgroup commutes with base change by
`FiniteOrderFixed.endomorphismFixedSubgroup_baseChange`, which applies to
any endomorphism. Thus $T$ lies in the image of $Z_K$. Conversely, on
each test scheme, a point in this image commutes after every further
pullback with every point of $T$, since both lift to the commutative
$Z_K$. The [maximal torus centralizer theorem](../../GroupScheme/Absolute/MaximalTorusCentralizerProof.md)
identifies this centralizer with $T$. The two inclusions give equality of
subgroup functors and hence an isomorphism $Z_K\simeq T$. The torus
property descends to $F$ by `IsTorus.of_baseChange`.

## Regularity of rational points

`StableRepresentatives.regular_of_geometric` takes a regular model for
$p$ whose full centralizer is a torus. For any rational $q$ with
$q_K=x^{-1}p_K\varphi_K(x)$, put $a=\operatorname{Int}(x)$. The identity
$p_K\varphi_K(x)=xq_K$ gives
\[
 (A_p)_K\circ a = a\circ (A_q)_K .
\]
Transporting both maps of the Borel pair by $a^{-1}$ gives the geometric
semisimplicity witness for $q$.

Over $F$, take the closed subgroup representing the fixed functor of
$A_q$, given by the [equalizer construction](../../GroupScheme/EndomorphismFixedSubgroup.md).
After extension to $K$ the displayed identity identifies its functor with
the inverse image under $a$ of the fixed functor at $p$. This is represented
by $Z_K$ with its embedding followed by $a^{-1}$. Uniqueness of representing
objects and descent of the torus property therefore give a torus over $F$
at $q$. It is smooth, commutative and connected, and affine by its closed
embedding in $J$. Applying `IdentityComponent.isoOfIsOpenImmersion` to its
identity map identifies it with its neutral component. This supplies all
fields of a regular model for $q$.
