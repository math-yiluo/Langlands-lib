# Comparing middle and ordinary bounds

`Langlands.Geometry.Perverse.OrdinaryBoundsStatement` concerns the category `Db ℓ X` on a scheme with noetherian underlying space, for any prime ℓ. It asserts closure under both ordinary derived truncations and the following implications for every integer $n$.

$$
  {}^pD^{\le n}\subseteq D^{\le n},\qquad
  D^{\ge n}\subseteq {}^pD^{\ge n}.
$$

Here the ordinary classes are restricted to `Db ℓ X`. The middle classes denote the predicates `le` and `ge` of `Langlands.Geometry.Perverse.Basic`. If the topological Krull dimension of $X$ is at most a natural number $d$, the statement also gives

$$
 D^{\le n-d}\subseteq {}^pD^{\le n},\qquad
 {}^pD^{\ge n}\subseteq D^{\ge n-d}.
$$

In particular, for dimension at most zero the two pairs of bounds coincide. The last clause also asserts existence of middle truncation triangles `HasMiddleCut ℓ X n` at every cut in that case, including the empty scheme.

This internal comparison comes from bounding the dimension of a point closure by that of the entire space in the support inequality. To use the dual implications by orthogonality inside the constructible subcategory, one needs ordinary truncations to preserve bounded constructibility. The comparison uses the predicates directly and assumes no perverse t-structure. This module states the result.
