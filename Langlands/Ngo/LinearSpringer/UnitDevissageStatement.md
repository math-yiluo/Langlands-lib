# The unit dévissage of the linear local Picard group

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.6.2, printed p. 46: the normalization $B^\flat$ of $B$ is the ring
of integers of $E$, and there is a dévissage
$$1\to (B^\flat)^\times/B^\times\to E^\times/B^\times\to E^\times/(B^\flat)^\times\to 1,$$
where $E^\times/(B^\flat)^\times$ is a free abelian group with a basis indexed by
the connected components of $\operatorname{Spec}(B^\flat)$.

## Statement

`Langlands.Ngo.LinearSpringer.UnitDevissageStatement` asserts, for every field
$K$ and every monic polynomial $P$ over $K[[t]]$:

1. `orderUnits P ≤ normalizationUnits P`: the image of $B^\times$ in $E^\times$
   lies in the image of $(B^\flat)^\times$, where $B^\flat$ is
   `normalization P` of `Langlands.Ngo.LinearSpringer.SpectralOrder`;
2. for every commutative group $A$ and every homomorphism $v$ from $E^\times$
   onto $A$ whose kernel is the image of $(B^\flat)^\times$, there is a
   homomorphism $w$ from $E^\times/B^\times$ onto $A$ with $w[e]=v(e)$, whose
   kernel is the image of $(B^\flat)^\times$ in $E^\times/B^\times$, that is
   $(B^\flat)^\times/B^\times$.

With $A$ the free abelian group on the connected components of
$\operatorname{Spec}(B^\flat)$ and $v$ the family of valuations of $E$, item 2
is Ngô's exact sequence together with the canonical basis of the last term.
The valuations are stated in
`Langlands.Ngo.LinearSpringer.SpectralNormalizationStatement`, for $P$ of
positive degree with separable generic fibre: it gives a surjective
homomorphism $E^\times\to$ `Multiplicative (Branch P → ℤ)` whose kernel is
`normalizationUnits P`, so item 2 applies to it. This file contains only the
group-theoretic part.

## Scope

The geometric parts of §3.6.2 are not stated here: that
$(B^\flat)^\times/B^\times$ is the group of points of the neutral component of
$P_{\bar v}(J_a)$, and that $E^\times/(B^\flat)^\times$ is its group of
connected components. The identification of $E^\times/B^\times$ with the points
of the local Picard group is `SpringerPicardStatement`.

## Mathematical justification

The map $B\to E$ factors through $B^\flat$, since $B$ is integral over the disc
when $P$ is monic. So a unit of $B$ maps to a unit of $B^\flat$. Item 2 is the
third isomorphism theorem for the subgroups
$B^\times\subseteq (B^\flat)^\times\subseteq E^\times$ of the commutative group
$E^\times$.
