# Separation of the infinite places with a common Hecke bound

For a Hecke datum $D$, local symmetries $σ$, a bound $d$ and a function $z$ on the adelic group, `separatedAt` consists of the symmetric tests satisfying the bound whose values have the form

$$ g(p) = \left(\prod_{v\mid ∞} u_v(p_v)\right)c\, z(p), $$

with each $u_v$ in the local test space of slices and $c$ a complex scalar.

`BoundedSlicesStatement` assumes the three analytic slice statements, `PlaceTestsStatement` and `InfiniteSlicesStatement`. The central subgroup of the Hecke datum is trivial. At each infinite place the centre and twist are compatible with splicing and the infinite compact subgroup is closed under splicing. For any initial bound $b$ there is a bound $d$ with exactly the same finite level and the following property.

Suppose $z$ is unchanged by replacing any infinite coordinate. A symmetric test satisfying $b$ and factoring as $a z$, where $a$ depends only on the infinite coordinates, is approximable arbitrarily well in adelic Haar $L¹$ by the complex span of `separatedAt` for $d$ and the same $z$. The bound $d$ is uniform in $z$, the test and the tolerance. The statement makes no assertion of an exact finite sum expansion.

This internal reduction for the restricted Hecke comparisons in Arthur, §1.5, Theorem 1.5.2 and (1.5.3)–(1.5.5), and Mok, §2.5, Theorem 2.5.2 and (2.5.1)–(2.5.8), combines one-place Haar approximation and the bounds for products of slices, iterating over the finitely many infinite places.
