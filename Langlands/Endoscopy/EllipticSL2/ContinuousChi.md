# Continuous χ-data for the elliptic torus of SL₂

For the root $+2$ of the elliptic torus of Kaletha, *Lectures on the Stable
Trace Formula with Emphasis on SL₂*, Example 3.37, let $E=F[\sqrt d]$ with
$d$ nonsquare. The scalar restriction for χ-data in Langlands and Shelstad,
*On the definition of transfer factors*, §2.5, and Kaletha, *On L-embeddings
and double covers of tori over local fields*, Definition 3.4.5, takes the
form `IsChi` here. It requires that $\chi:E^\times\to\mathbb C^\times$
restrict on $F^\times$ to the quadratic norm character. The conjugation
identity follows from `IsChi.conjugate`. The constructions below provide
continuous choices in this example.

## Totally disconnected fields

`exists_continuousChi_of_totallyDisconnected` assumes a totally disconnected
proper nontrivially normed field of characteristic zero and `LocalClasses d`.
The latter is available for the nonarchimedean local fields of `localStatement`.
The desired scalar character is `liftSign` evaluated on `rootKernel`.
It is trivial near $1$ by `normWeight_eventually_eq`. The scalar inclusion
is a closed embedding. The units of $E$ are locally profinite by the
finite-dimensional topology and total disconnectedness of both coordinates.

`Topology.exists_complex_character_extension_of_inducing` gives the
following extension argument. Suppose $f:A\to B$ induces the topology on
$A$ and $B$ is a locally profinite abelian group. If $\eta$ is trivial
near $1$ on $A$, van Dantzig's theorem gives an open subgroup $V$ of $B$
with $f^{-1}(V)\subseteq\ker\eta$. Let $g$ be the composite of $f$ with
projection onto $B/V$. Descend $\eta$ to $A/\ker g$ and extend it along
the injection into $B/V$ by divisibility of $\mathbb C^\times$. Pullback
to $B$ is continuous because its restriction to the open subgroup $V$ is
constant. Applying this to the scalar inclusion proves the assertion.

## Real field and parameter comparison

For $F=\mathbb R$, `realChi` uses the angular character of weight one,
$z\mapsto z/|z|$, after a real algebra identification of $E$ with
$\mathbb C$. Real scalars map to their signs, exactly the real norm
character. The map is continuous by its formula on the nonzero locus.

For either field, write $T$ for the norm-one torus and $h(x)=x/\bar x$.
For continuous χ-data, `continuousComparison_iff` proves that the unique
continuous character $\theta$ of $T$ satisfying
$$\chi(x)^2\theta(h(x))=1\quad(x\in E^\times)$$
is `continuousInverseRestriction`, the inverse of the restriction of $\chi$
to $T$. The inclusion of $T$ in $E^\times$ is continuous, and the equality
of characters follows from `IsChi.comparison_iff` after forgetting continuity.
