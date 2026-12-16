# Orders of the two actions

`Langlands.Ngo.Nonstandard.pairedOrder` proves
[`PairedOrderStatement`](PairedCharacteristic.md) for a finite group $\Gamma$
acting compatibly on a nonstandard pair. Let $r_A$ and $r_B$ be the actions
on the integral character lattices and $f=\psi^*$ the rational pullback from
$B$ to $A$.

For either action, `mem_character_ker_iff` detects its kernel on rational
characters. The identity remains the identity after scalar extension. In the
other direction, evaluate the rational identity on $1\otimes x$ for each
integral character $x$. The injectivity of rationalization, proved by
[`characterRatMap_injective`](DenominatorProof.md), then gives $r(g)x=x$.

The character part of `Isogeny.ActsTogether` gives
$$
  r_{A,\mathbb Q}(g) f(x) = f(r_{B,\mathbb Q}(g)x).
$$
If $g$ fixes the first space pointwise, injectivity of $f$ shows that $g$
fixes the second. Conversely, surjectivity of $f$ gives the reverse implication.
Thus the two integral kernels coincide. By `QuotientGroup.quotientKerEquivRange`
each image has the cardinality of $\Gamma$ modulo this common kernel. This
computes the orders of the actual images even if the action has a kernel.

Finally, [`weylComparison`](WeylComparisonProof.md) supplies an isomorphism
of the two Weyl groups. Its underlying equivalence gives equality of their
cardinalities independently of the monodromy calculation.
