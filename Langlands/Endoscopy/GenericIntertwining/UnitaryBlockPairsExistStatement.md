# Induced and Asai pairs of a unitary parameter

`UnitaryBlockPairsExistStatement` supplies the family required by
`ArthurNormalization.UnitaryBlockPairs` in the unitary normalization for
AGIKMS §1.7, Proposition 1.7.2. This is a compatibility assertion derived
from the block description in `ClassicalBlockPairs`.

Let \(E/F\) be a quadratic extension of a \(p\)-adic field. Fix an
element \(w\) of \(W_F\) outside \(W_E\), a natural number \(r\) specifying
the Asai sign, and a Levi datum of linear type. Let \(X_\chi\) be matrix
parameters of the Langlands group over \(E\). For every restricted standard
weight \(\chi\), assume that the parameter at \(-\chi\) has the same
dimension and conjugacy class as the dual of \(X_\chi\) conjugated by
any outside lift. In particular \(X_0\) is conjugate self-dual.

There is a family of Weil–Deligne pairs over \(F\), with continuous
underlying Weil actions, such that for every presentation
\(\beta=\chi-\chi'\) of a nonzero restricted coroot in standard weights
the pair at \(\beta\) is equivalent to

* the induction to \(W_F\) of the Artin pair of
  \(X_\chi\otimes X_{\chi'}^\vee\) when \(\chi'\ne-\chi\), or
* the Artin pair of `Tower.asaiL` of \(X_\chi\) with the given \(r,w\)
  when \(\chi'=-\chi\).

Equivalence includes monodromy. In particular the same pair must work
for the presentation \((-\,\chi')-(-\,\chi)\). The claim concerns the
chosen lift and sign and imposes only continuity away from these coroots.
