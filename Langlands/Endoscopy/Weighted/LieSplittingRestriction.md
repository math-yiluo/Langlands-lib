# Restriction of a Lie splitting

For the normalization comparison motivated by Mœglin–Waldspurger I.6.3 (13), p. 164, a covering Levi can have a larger central torus than its derived group. Here is a group-theoretic restriction argument for the splitting cochain in that comparison.

Suppose an injective equivariant homomorphism $\iota:S_0\to S$ pulls the stabilizer of the given point back to the stabilizer of a point for $S_0$. Let $p$ be a Lie splitting for $S$. The data `LieSplitting.Restriction` consist of this map with the indicated properties and lifts of the following elements, for a single stabilizer element $u$.

* The new conjugator maps to $g u$.
* The coroot products map to $r_\sigma$.
* The normalizer words map to $u^{-1} n_\sigma u$.

The smaller stabilizer serves as its own coordinate group. Its commutativity follows from injectivity and the commutative coordinates of the given splitting. In particular $u$ commutes with $r_\sigma$, so the new product maps to $u^{-1}(r_\sigma n_\sigma)u$. Local constancy descends by injectivity. Substituting the formula for the conjugator gives

$$\iota(z_{0,\sigma})=u^{-1}z_\sigma\,\sigma(u)$$

for the raw cochain, before inversion. This puts it in the smaller stabilizer and yields the splitting identity by cancellation followed by injectivity. `splitting` constructs the resulting Lie splitting and `raw_image` identifies the image of its cocycle in the larger stabilizer.
