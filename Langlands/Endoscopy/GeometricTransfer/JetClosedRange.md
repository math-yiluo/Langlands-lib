# Realizing a family of Taylor coefficients

Mœglin–Waldspurger, vol. 1, I.5.2 (3), pp. 122–123, construct a
cuspidal representative with the prescribed infinitesimal expansions
on the elliptic chambers. This module gives a functional analytic
criterion for doing the matching one finite order at a time. It is a
derived lemma. The argument in the book averages a smooth extension.

Let $T:E\to\mathbf C^I$ be continuous and complex linear.
`JetLifts.SmallRepresentatives T` asks that for each neighborhood $U$
of zero some finite set of coordinates have the following property.
If $Tx$ vanishes on them, there is $y\in U$ with $Ty=Tx$.

Suppose the additive uniform space $E$ is complete and first countable,
with continuous scalar multiplication. Apply `SmallLifts.closed` from
[JetLifts](JetLifts.md) to the surjection onto the actual image and the
inclusion of that image into the product. Equality in the image is
coordinate equality, so the hypothesis supplies the small lifts. This
proves `SmallRepresentatives.closed`.

A family matched on every finite set lies in the closure of the image,
since each product neighborhood contains a neighborhood depending on
only finitely many coordinates. Thus `realize` gives a single preimage.
In `realize_orders` the coordinates carry natural number orders. Taking
the supremum of the orders in each finite set proves the same conclusion
when each initial range of orders can be matched by a single test. The
index set can be arbitrary and there is no compatibility assumption on
the chosen tests as the bound increases.
