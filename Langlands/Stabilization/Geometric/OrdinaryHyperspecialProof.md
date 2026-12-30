# Proof of the ordinary comparison at a common level

`ordinaryHyperspecial` proves `OrdinaryHyperspecialStatement`. Its first
conclusion derives the expansion of the orbital residual coordinates
and their vanishing outside the stable basis. Its second conclusion
assumes `HyperspecialIndependenceStatement` and applies it to the two
ordinary families.

## The expansion for one family

Fix a quasi-split setting with $V_{\rm ram}\cup V_{\rm fund}\subseteq V$
and a semisimple part $p$. The consequence `ordinaryStableRows` of
`ordinaryLevelInduction` gives the vanishing and, for all sufficiently
large $S$, writes each residual coordinate over $p$ as the sum of a
unit row and a weighted sum over the proper Levis. Fix a realization
of the elliptic table at such an $S$.

For each `BoundedRow`, the support of the indicator summand is contained
in the image of the finite set `cls`. Evaluate the finite-support sum
on that image. The injection of classes permits reindexing, and the
domain condition removes the indicator. The two factors are now the
specified elliptic coefficient and the specified local value.

In the full-group row, the given local value is the transferred integral.
Use `stableFunction_eq` for the unramified quasi-split pair. Every
extension of the trivial datum is the identity, so the sum over the
other extensions is zero. The transferred integral therefore equals the
stable function on the bounded class.

For a proper Levi, move the stable domain mask into the restriction
coefficient, by cases on membership in the induced stable domain.
The support condition reduces the sum over Levi basis elements to the
image of the finite restriction support. After reindexing, the row
calculation applies to each element of that support. For fixed labels
$a,j$, write $r_\nu$ for the masked restriction coefficient, $N$ for
its finite support in the table, and $C$ for the one set of bounded
classes used for every $\nu\in N$. The exchange of finite sums is

$$
\sum_{\nu\in N} r_\nu
    \sum_{\ell\in C} b^{M_j}_{\rm ell}(\nu\ell)\,s^G_{M_j}(\ell)
=\sum_{\ell\in C}
    \left(\sum_{\nu\in N}r_\nu b^{M_j}_{\rm ell}(\nu\ell)\right)
    s^G_{M_j}(\ell).
$$

The parenthesized coefficient is `P.bS a (some j) l`.
Split the sum over `Option Λ` into the full group with weight one and
the proper Levis. The equivalence `levi` enumerates the latter by `Λ`
and `ratio` identifies their Weyl weights. This proves
`LargeSetting.Expansion` with the original threshold for the entire
part, independent of the labels and the realization.

## The comparison

Intersect the two eventual expansion conditions and choose a common
level above the resulting threshold by cofinality. Use the stable indices
of the first basis as labels. The coordinate maps are $d\mapsto d$ and
$d\mapsto e(d)$, with subtype proofs forgotten. The two realizations
give the same `bS`, weights and finite sets, with stable functions
computed respectively from `X.transferred` and `t`.

These expansions and the two vanishing statements supply the last four
hypotheses of `HyperspecialIndependenceStatement`. The identification of
basis forms and the transport of transfer factors and weighted orbital
integrals are the given hypotheses at the comparison step. The conclusion
is equality of the invariant blocks minus their proper transfers as
linear forms on the common test space.
