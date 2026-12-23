# Geometry of the conjugator relation

Let $J$ and $G$ be group schemes over $S$, identified on tests over a scheme $U$ by a `LocalGroupIso` $e$. Let $x$ be a section of $J$ whose full centralizer is represented by $i:T\to J$. The aim is to control the morphism forgetting a conjugator between two members of a family of geometric conjugates of $x$.

The map `pairs` sends $(y,k)$ to $(y,kyk^{-1})$. Pulling it back along any pair of points gives the scheme of conjugators from the first point to the second. In particular, for $j:O\to G$, `inclusion j` sends a pair of points of $O$ to their images. Pulling `pairs` back along `inclusion j` gives a projection to $O\times_S O$.

## A product over a cover

Suppose a pair over $V\to U$ has the form $(gzg^{-1},hzh^{-1})$, where $z$ denotes the image of $x$ under $e$ on $V$. On every further test $W\to V$, a conjugator $k$ for the pair satisfies

$$
 k(gzg^{-1})k^{-1}=hzh^{-1}
 \quad\Longleftrightarrow\quad
 (h^{-1}kg)z=z(h^{-1}kg).
$$

The right side means that the inverse image of $h^{-1}kg$ under $e$ belongs to the centralizer. The representing property gives a unique $t\in T(W)$ with $k=h\,e(i(t))g^{-1}$. Naturality of $e$ makes this formula compatible with restriction. In `trivialization` the formula supplies a map from $V\times_S T$ and the existence and uniqueness on tests prove the pullback universal property.

## Descent

Assume that $T\to S$ is smooth with geometrically connected fibres. The projection $V\times_S T\to V$ inherits those properties and is surjective by the identity section. When $V\to W$ is faithfully flat and quasi-compact, `projection_of_cover` descends smoothness to the conjugator projection over $W$, descends geometric connectedness along the surjective cover and proves surjectivity by lifting points.

In `projection` take $W=O\times_S O$. First pull back the faithfully flat quasi-compact map $U\to S$. The local conjugacy hypothesis on $O$ then supplies two successive faithfully flat quasi-compact covers, one for each member of the pair. Restrict the first conjugator to the second cover and apply `projection_of_cover` to the composite. This proves that the projection to $O\times_S O$ is smooth and surjective with geometrically connected fibres.
