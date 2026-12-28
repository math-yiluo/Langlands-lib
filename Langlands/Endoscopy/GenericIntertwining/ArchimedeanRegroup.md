# Regrouping the factors of a signed path

The signed paths in `LiftScalar` record signs at three consecutive chambers. The absolute and folded systems can contain indices that remain in the Levi at all three chambers. Their restriction to the split centre is zero and there is no corresponding wall. The following finite product argument allows those indices to be omitted before using `Path.Rays`.

A `Path.Projection T P` assigns a target index to each source index and commutes with negation on the signed source support. Each source index must satisfy one of two conditions.

* Its image lies in the target support and has the same signs at the three vertices.
* Its image lies outside that support and the three source signs are equal.

`Projection.changes` proves equivalences for membership in each of the three inversion sets and in the returning set. On the signed support, having negative sign is equivalent to failing the positive membership test. This expresses the four sets solely in terms of the three signs. Constant signs give none of these patterns, including the second inversion pattern whose initial sign is unrestricted.

`Projection.group` takes the product of a commutative monoid valued function over each fibre in the signed source support. The membership equivalences and a finite product over fibres give `prod_first`, `prod_second`, `prod_direct` and `prod_returning`. Negation identifies the opposite fibres, so `prod_pairs` recovers the product of both orientations of every returning index. No injectivity or surjectivity of the index function is required.
