# Evaluating ordered coset coefficients

`PacketTable.Transfers.orderedWeights` proves
[`OrderedWeightsStatement`](OrderedWeights.md). Given
`Descent.StrictOrbitStatement` and `LocalGroup.OrderedStrictStatement`,
it takes the presentations, levels and coefficient identities of
`WeightDescent` at a cut and derives [`CosetDescent`](OrderedCosets.md).

## A common functional for all rows

Fix a level, a central power and a point where the coset is strict.
Apply [the strict comparison](OrderedStrict.md) to get labels $v$ on
ambient orbits and $w$ on Levi orbits. Define $f$ on `Cut.Symbol` by
these two functions and set $f(\ast)=0$ for the additional symbol `none`.
The three clauses of `CosetLabels` give exactly the equalities needed
for `Quot.lift`. A missing class on either side has value zero, and a
Levi class meeting the coset has the same value as each corresponding
ambient class.

Extend the resulting function on the quotient linearly by
`Finsupp.linearCombination`. On the column of a symbol $t$ the resulting
functional satisfies
$$
  \varphi(e_{[t]}-e_{[\ast]})=f(t)-f(\ast)=f(t).
$$
Thus for a measured row with symbols $t_j$, weights $a_j$ and
discriminant multipliers $D_j$, its vector evaluates to
$\sum_j (a_j/D_j)f(t_j)$. This is [`Measured.eval`](OrderedDescent.md)
with the appropriate label function. The strict comparison identifies
these sums with the ambient orbital integral on `liftedCoset` and the
Levi orbital integral on `baseCoset`. The definitions of the two tests
agree directly with the tests in the comparison.

## Evaluating the two identities

On the source, apply $\varphi$ to the vector equality for each row
$\delta$. Linearity through both finite sums leaves the factors
$\chi_z^n$ and $c_{z,n,\delta}(\gamma)$ unchanged.

On the ordered product, take the functionals $\varphi_+$ and $\varphi_-$
from the two strict cosets. `TensorProduct.map` followed by
`TensorProduct.lid` sends $u\otimes v$ to $\varphi_+(u)\varphi_-(v)$.
By `OrderedOrbits.target` and `Distribution.tensor_apply_tensor`, this
product on the two ambient vectors is the target distribution evaluated
on the tensor of the lifted tests. The same calculation on the two Levi
vectors gives the target value on the tensor of the base tests. Each
pair retains its single index $\gamma$ and coefficient
$c_{z,n,\delta}(\gamma)$.

Both arguments work at every power for which the respective strictness
and coefficient identity hold. The eventual bounds can therefore depend
on the chosen point or pair of points as in `WeightDescent`, and each
bound still works for all rows $\delta$.
