# Product Haar measure on the Harris split-centre quotient

Kottwitz's rational orbital expansion integrates the adelic test function
using the Haar measure on the quotient by the connected real split
centre. For the factorization outside the exceptional primes, the finite
level has volume one. See Robert E. Kottwitz, *On the \(\lambda\)-adic
representations associated to some simple Shimura varieties*, Invent.
Math. 108 (1992), Lemma 4.1 and §5, printed pp. 660–663.

The norm-one adelic realization makes `QuotientPoints` locally compact
and Polish. The finite factor is locally compact and second countable
by its closed embedding as the slice with real coordinate one.

`productHaarMeasure` equips the finite factor with Haar measure
normalized at the compact open subgroup \(J\). It pushes the product
of this measure and the given real norm-one Haar measure to the Borel
space `QuotientPoints` via the identity continuous group equivalence.
Product Haar and evaluation on measurable rectangles give
\(\mu_H(B\times J)=\mu_1(B)\).

In the division-algebra case the rational subgroup is discrete and
its left quotient is compact. The compact quotient unimodularity
theorem gives right invariance of the ambient left Haar measure.
Uniqueness of left Haar measure up to a scalar gives right invariance
of `productHaarMeasure`, completing the `IsProductHaar` property.
