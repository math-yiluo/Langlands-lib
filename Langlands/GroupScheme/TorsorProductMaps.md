# Maps and isomorphisms of contracted products

Let \(H/S\) be a commutative group scheme. Fix any contracted products of
the \(H\)-torsors involved, in the sense of `TorsorProduct`. The class
of a pair of points \((p,r)\) on a common test scheme is written \([p,r]\).

`ContractedProduct.existsUnique_hom` gives the universal property for a
torsor target. A rule on pairs, natural in the test scheme and equivariant
in each variable separately, comes from a unique arrow of torsors. Indeed,
evaluating the rule on the projections gives a balanced map of schemes.
Descend it by `existsUnique_desc`. To check equivariance, work locally with
a representative and translate its first component. The resulting map is
invertible by `EquivariantMap.toHom`.

This proves the following internal consequences of the universal property.

* `map` takes \([p,r]\) to \([u(p),v(r)]\) for arrows \(u,v\). It respects
  identities and composition, even when intermediate products are chosen
  independently.
* `braiding` takes \([p,r]\) to \([r,p]\). Applying the reverse braiding
  gives the identity by testing on pairs.
* `associator` takes \([[p,r],l]\) to \([p,[r,l]]\). First descend in
  \(p,r\) with \(l\) as parameter using `exists_param`. The balancing
  identity follows by moving a translation from \(p\) onto the inner
  pair on the right. Equivariance in the two remaining variables can be
  checked locally on representatives, so `existsUnique_hom` applies.
  `triple_ext` gives uniqueness by two successive tests on representatives.

These constructions compare the given products without choosing products
for the entire groupoid.
