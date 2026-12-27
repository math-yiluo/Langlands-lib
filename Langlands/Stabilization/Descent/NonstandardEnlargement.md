# Restricting the comparison to fewer places

`NonstandardEnlargementStatement` gives the tensor argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.9.6, pp. 930–931. Suppose $V\subseteq S$ are finite sets of
places of a number field. `Comparison.restrict` keeps the pins, triples,
measures and orbital data at the places of $V$. Write $I=S\setminus V$.

`Expansion` is the evaluation of (2) on a test extending the product $f$
of Lie algebra tests at $V$. It separates two terms.

* For the full group, `insertTests` keeps $f$ on $V$ and inserts fixed
  tests $a_v$ for $v\in I$. Evaluate the coefficient over $S$ on any
  extension of this enlarged product.
* For the other Levis, evaluate a tensor $z$ of nilpotent distributions
  over $V$ on $f$.

Assume such expansions on both sides with respective tests $a,b$ and
tensors $z,z'$. At every extra place require $a_v,b_v$ to match.
In the intended application these tests implement evaluation at the
unramified unit on nilpotent distributions. The implication allows any
fixed matching tests for which the displayed expansions hold.

For every identification of the local nilpotent duals on $V$, `ProperTerms`
requires $z,z'$ to be two sums of contracted tensors, with the same weights
on corresponding terms. In (2) the weights are $|W^M|/|W^G|$.
The `Summand` data of [NonstandardReduction](NonstandardReduction.md)
include the comparison on covers, covolume identities, compatibility of
induction, and local and global splitting data. Here each Levi is proper,
so the full-group equality in `Summand` has an empty hypothesis.

Assume the germ conditions on both charts over $S$. If the two unipotent
coefficients correspond there, they also correspond over $V$. The
conclusion includes existence of a realizing tensor over $V$. The
geometric expansions, the data for the proper Levis and matching at the
unit are inputs to this result.
