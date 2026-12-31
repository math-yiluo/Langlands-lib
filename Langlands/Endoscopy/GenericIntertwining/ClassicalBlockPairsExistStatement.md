# Weil–Deligne pairs from the standard weight spaces

`ClassicalBlockPairsExistStatement` is a well-definedness assertion for
the base-field case of `ArthurNormalization.BlockPairs`. It is derived
from the description of the adjoint weights in `ClassicalBlockPairs`,
used here for the normalization in AGIKMS §1.7, Proposition 1.7.2.

Let \(F\) be a \(p\)-adic field and \(L\) a classical Levi datum. Assign
to each weight \(\chi\) a matrix parameter \(X_\chi\) of the Langlands
group over \(F\). For each restricted standard weight, assume
\(X_{-\chi}\) has the dimension and conjugacy class of the contragredient
of \(X_\chi\). This includes self-duality at zero.

There is a family of Weil–Deligne pairs over \(F\) with continuous
underlying Weil representations. For **every** expression of a nonzero
restricted coroot as \(\beta=\chi-\chi'\) in standard weights, its pair
is equivalent to the Artin pair of

* \(X_\chi\otimes X_{\chi'}^\vee\) if \(\chi'\ne-\chi\),
* the signed square of \(X_\chi\) if \(\chi'=-\chi\), with the sign
  `squareSign` of the Levi kind.

The compatibility issue is that the same difference can be written
as \((-\chi')-(-\chi)\). Equivalence here includes monodromy. The
statement imposes only continuity on entries away from the indicated
differences. It concerns the base-field formula, leaving the induced
and Asai pairs of `UnitaryBlockPairs` separate.
