# The unique pair of roots of positive order

For a toral point $Z$ over the separable closure of a nonarchimedean local
field $F$, `ToralPoint.OnePair F Z M i d` means that $i$ and its opposite
belong to $M$, $Z(\alpha_i)$ has order $d>0$, and every other root in $M$
except the opposite has order zero. The order at the opposite is also $d$,
by `OnePair.opposite_order`. All orders use the extension of the normalized
valuation of $F$.

The two results for `RootInduction` concern the inducing subsystem $S$ in
the Levi root set $M$. Take a regular parameter on $S$ for an unramified
quotient, an integral orbit and a representative $Z$. Assume that $F$ has
prime characteristic $p$ with $p$ prime to the ambient Weyl order. Write
$s,m$ for the orders of the products over $S,M$, counting both signs.

* For $(s,m)=(1,1)$, `onePair_of_one` gives a pair in $S$ of order $1/2$
  and unit values everywhere else in $M$. The order of the product over
  $S$ supplies a positive-order root there. Apply
  `RegularParameter.PositiveFibre.character_bound` with the endoscopic
  chart to bound its order below by $1/2$.
* For $(s,m)=(0,2)$, `onePair_of_two` shows that all character values are
  fixed by inertia and gives a pair in $M$ outside $S$ of order one, with
  unit values everywhere else in $M$. Indeed all root values in $S$ are
  units, so `RegularParameter.unramified_of_unit_roots` applies. Positive
  orders are then at least one. The product over $M$ forces one such root.

In either case the opposite belongs to $M$ by reflection closure. The
proof removes the root and its distinct opposite from the finite product.
Twice the lower bound already equals the order of the product. Integrality
forces equality at both roots and order zero for every remaining factor.
This adapts the argument of `TransverseOrders` to the base terms in
Halleck-Dubé, Lemmas 16.20 and 16.21, pp. 158–160. In that setting
$m=s+2v(\mathfrak R^M_{M'})$ because the inner resultant accounts for
one sign of each complementary pair. Thus (16.4.1) gives $(1,1)$ in
Lemma 16.20 and (16.4.3) gives $(0,2)$ in Lemma 16.21. The classification
uses only these base orders and gives no orbital count.

When both signs lie in $S\subseteq M$, `InducedDatum.restrict_onePair`
transfers the pair to the copy of $S$ in an induced datum. It uses the root
index equivalence, its compatibility with opposites, and the equality of
root evaluations under restriction of the toral vector.
