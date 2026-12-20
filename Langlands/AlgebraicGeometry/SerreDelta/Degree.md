# Numerator degree and normalization defect

For a finite map $\xi: Z \to Y$ over a field $k$, let
$Q=\operatorname{coker}(\mathcal O_Y\to\xi_*\mathcal O_Z)$.
Suppose `IsBoundedMap ξ J I` holds and the closed subschemes cut out
by $J$ and $I$ are finite flat over $k$. Write $d_k(L)$ for the rank
of $V(L)$ over the field. The lemma `SerreDelta.degree_identity` gives

$$
\dim_k\Gamma(Y,Q)+d_k(I)=d_k(J).
$$

The first term is `serreDelta`. On an affine chart with rings $R\to C$
and $J=(d)$, boundedness identifies $C$ with $I$ as an $R$-module by
multiplication by $d$. Under this identification $R$ maps to $(d)$.
Thus the sections of $Q$ on the chart fit into the exact sequence

$$
0\longrightarrow C/R\longrightarrow R/(d)\longrightarrow R/I
\longrightarrow 0.
$$

`chart_rank` constructs the maps from the kernels of the three quotient
maps and applies rank-nullity over $k$. `local_rank` supplies those
quotient maps using exactness on affine opens for quasi-coherent modules.

To sum these identities, the proof uses the finite set of closed points
of $V(J)$. It contains the support of $Q$ because $\xi$ is an isomorphism
off $V(J)$, and it contains $V(I)$ because $J\subseteq I$. For each
point choose a bounded affine chart missing all the other points of this
set. Restriction identifies global sections of each of the three sheaves
with the product of its sections on the chosen charts. This gives finite
dimensionality on each chart from finiteness of the two closed subschemes
and the local sequence. Summing gives the result since the dimension
of the coordinate algebra of a finite scheme over $k$ equals its rank.

## Maximality on a normal source

`SerreDelta.maximal` assumes a bounded map with locally Noetherian
normal source. Any other numerator $L$ for $J$ satisfies $L\subseteq I$.
By the description of $I$ as the contraction of the extended ideal $J$
on $Z$, it suffices to prove $L\mathcal O_Z\subseteq J\mathcal O_Z$.

On an affine open of $Z$ write $R$ for its ring, $(d)$ for the pulled
back Cartier ideal, and $M$ for the pullback of $L$. We have
$(d)\subseteq M$ and $M^2\subseteq dM$. The bounded coordinate algebra
for $d,M$ is finite over $R$ by Noetherianity. Its universal property
gives a map to the total ring of fractions of $R$ since $d$ is regular.
There the images of its elements are integral over $R$ and hence lie
in $R$ by normality. In particular every $m\in M$ is divisible by $d$
in $R$, which proves the desired inclusion locally.
