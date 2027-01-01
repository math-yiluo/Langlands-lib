# Local matching on invariant stable values

`mixedSourceMatching` proves [the local matching criterion](MixedSourceMatching.md) for [the principal image](MixedPrincipalImage.md). The reverse direction uses the orbital values of a single stable test. This allows cancellation among coefficients in each class of the quotient.

## Evaluating the composite row

Fix a stable test $y$ and write $S_i(y)$ for its orbital value at a regular point $i$. Let $q$ be the quotient map for `related`. [Stable covariance](../SimultaneousTransfer/StableCovariance.md) with central element $1$ gives equality of the values at geometrically conjugate points. The hypothesis $S_{\tau p}(y)=S_p(y)$ on retained rows gives equality on the other generating pairs. Thus `Quot.lift` defines a function $e_y$ with $e_y(q(i))=S_i(y)$. Only the values need to be invariant.

For a retained row $p$, let $w_p$ be the composite coefficient vector supplied by `Reverse`. The lemma `collect` evaluates the grouped identity $q_* w_p=\delta_{q(p)}$ against $e_y$. The calculation is

$$
\sum_i w_p(i)S_i(y)
=\sum_a (q_* w_p)(a)e_y(a)
=e_y(q(p))=S_p(y).
$$

Here `Finsupp.linearCombination_mapDomain` gives the first equality. The next uses the singleton of weight one. Expanding the finite sum of linear maps identifies its value at $y$ with the sum on the left.

## One partner on a neighborhood

Fix a parameter $t$. In `reverseGerms`, `Reverse` supplies an open neighborhood $U$ of $t$ and a sum of descents $D$. Applying `SumData.existsMatches` to its descent identity and $y$ gives a source test $f$ matching $y$ for $D$. For each retained row $p$ over $U$, the hypothesis gives a regular row of the composite with underlying point $p$. By [composition of matching rows](../SimultaneousTransfer/CompositeRows.md), `composite_apply` identifies the local matching row at $p$ on $f$ with the sum on the left above. Hence the same $f$ works for all such $p$.

When `marked` holds, [`germs_of_covered`](../SimultaneousTransfer/ForwardDescent.md) uses the supplied forward cover and [stable local constancy](../SimultaneousTransfer/StableLocal.md) to give a local stable partner for every source test.

Both directions use [matching covariance](../SimultaneousTransfer/MatchingCovariance.md) with `orbitalCharacter`, taking the same row twice and central element $1$. The character factor is then $1$, so the row computed using `NormData.consistent` equals the row using the original representatives `M.reps`. The original parameter space, both orbit parameters and `C.matching` supply the remaining data of `GermsOnImage`.
