# Stable integrals at representative flags

This construction uses James Arthur, *A stable trace formula I*, §8,
pp. 104–106. The stable integral on an extension of a Levi datum occurs
in (8.2). At a representative of an extension orbit we compare it with
the integral on the corresponding flag by computing both from (8.1)
and the proper summands of the stable recursion. The comparison concerns
the extra place in `OnePlaceExtensionClasses`.

## The ordinary transfer row

Fix a stable entry $a=(p,\ell)$ of an unramified Levi system $U$.
For a quasi-split pair, `OrdinaryRow` uses the trivial datum and a local
model whose place set is a singleton at the specified finite place. Its
element maps to the trivial-datum class of $\ell$. The input on the
ordinary classes is a bijection of the two finite supports preserving
both normalized transfer factors and the individual orbital integrals.
`OrdinaryRow.transferred` uses the trivial image law, the local model's
transfer formula and `BoundedRow.Reindex.value_eq` to identify (8.1)
with the sum of this row.

`corrected` is zero unless the pair is quasi-split and unramified.
In the remaining case it subtracts from the indicated row the sum of
$\iota$ times the stable function at each proper extension of the
trivial datum. `stable_eq_corrected` follows from the defining recursion
of `UnramifiedLeviSystem.stableFunction`. Only the active case needs an
ordinary row. If the pair is active and the proper extension set is
empty, `stable_unweighted` identifies the stable function with the
ordinary row itself.

## Residual indices and flags

`StableParameters` assigns a partial stable entry to each label of each
proper Levi of a level. Its `integral` uses the level's own weighted
orbital integrals and transfer factors in `corrected`, with zero outside
the parameter domain. `RowAt` requires a parameter at each proper Levi
index under consideration and the stable weights of the level to be
given by this function. It also requires that the parameter and the
extension entry have matching recursions in the sense of
`UnramifiedLeviSystem.Matching`. The ordinary row comparison at the
parameter is needed when it is active. `stable_at` first uses the
matching theorem by induction in dimension, then the corrected formula.

For a full group index `RowAt` requires an active unweighted pair with
no proper terms, and the ordinary row comparison on the unit. The
transfer law of the indexed unramified product identifies that row with
the stable orbital evaluation at the unit. Neither calculation requires
the coefficient of the index to be nonzero.

`stable_at_flag` uses the same computation for the auxiliary group and
for the distinguished quasi-split contribution. `OnePlace.ofOrdinaryRows`
uses these equalities at the representative flags to construct
`StableRows`. The singleton models, support comparisons, parameter
choices and matching under the stabilizer remain geometric inputs.
The extension to the entire orbit is then `StableRows.classes`.
