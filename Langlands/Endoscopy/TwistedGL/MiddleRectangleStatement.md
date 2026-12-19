# The middle rectangle on induced GL modules

`MiddleRectangleStatement` is the two-column comparison in AGIKMS,
Theorem 3.4.2, pp. 73–76. It allows arbitrary strict rows of tempered
blocks with unitarizable irreducible quotients, and any two global
orders with weakly decreasing real exponents. In the twisted application
one starts with the rows in the order given by the pinned involution.

Write \(D\) for the flattened shape, \(\pi\) for the flattened blocks,
\(s\) for the row exponents in that order, and \(J\) for the row
quotients. The outer permutation \(\sigma\) moves rows intact, inducing
\(\tau\) on the flattened indices. Read \((\pi,s)\) in order \(r\) and
\((\tau\pi,\tau s)\) in order \(r'\). Reading in order \(r\) means
applying the permutation \(r^{-1}\) to the data.

The statement asserts existence and uniqueness of four normalized maps
in these models, with the same additive character and self-dual measure.

* The two `IsReorderingValue` maps \(A,A'\) return the global orders
  to the respective row orders.
* `IsAcrossOrders` specifies \(U\) for \((r')^{-1}\tau r\), from one
  global order to the other. The target identification is transport
  along equalities of the data, as in `IsNormalizedTo`.
* \(R\) is the normalized value for \(\sigma\) on \(J\) at zero.

Both horizontal maps \(U,R\) are bijective. Let \(d,d'\) be `fromRows`
and `fromPermutedRows` at zero, using the same family of row maps.
For every section the asserted equality is
\[
              d' A' U f= R d A f.
\]
It holds for every choice of intertwiners from the individual real twisted
products to the given quotients. In particular, taking the maps onto
the images of the normalized row reversals gives the quotient realization
of the two columns. Identifying these columns with the ones obtained by
pinned pullback and by the final inducing equivalences is separate.

In the notation of `TwistedWeylStatement`, the two orders for the
application are \(\theta(w_2)\) and \(w_2\) on block labels. The relation
between the row reversals permits the lift of the outer permutation to
be used before taking their images. This accounts for the version of
Step 3 with projections out of the original row inductions. The direct
refined operator for \(\tau\) on \((\pi,s)\) can be singular. The
rectangle asserts a value only for the four displayed regular arrows.
