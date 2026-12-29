# Haar images of proper homomorphisms

Let $f:X\to Z$ and $g:Y\to Z$ be proper homomorphisms of topological groups with their Borel measurable structures. Suppose that $Y$ and $Z$ are locally compact and $Z$ is second countable. Fix Haar measure $\mu$ on $X$. Then `KPTraceHaarImagesStatement` gives
$$
f(X)=g(Y)\quad\Longleftrightarrow\quad
\exists\text{ Haar measure }\nu\text{ on }Y,\quad g_*\nu=f_*\mu.
$$
This criterion allows the Haar measure on one centre to be chosen using equality of images in a common group.

## Proof

A proper map has closed image. If $f(X)$ met the complement of $g(Y)$, its inverse image under $f$ would be a nonempty open set, whereas the inverse image under $g$ would be empty. Equal pushforwards of measures positive on nonempty open sets exclude this. Interchanging the two maps proves `kpTrace_range_of_map`.

Conversely, give the common image subgroup its Borel structure. The two homomorphisms with codomain restricted to this subgroup remain proper and are surjective. Thus they push Haar measures forward to Haar measures on the subgroup. It is locally compact and second countable, so uniqueness of Haar measure up to a positive scalar gives a rescaling of Haar measure on $Y$ with the desired pushforward. Composing with the inclusion of the subgroup proves the identity on $Z$.
