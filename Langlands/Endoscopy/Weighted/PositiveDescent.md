# Prime descent for a positive-normalized ordinary row

`PositiveRow` packages a local Lie family, a regular parameter with closed
rational orbits and identifications of their stabilizers with a common torus
equipped with the measure inducing the given stabilizer measures. Its value
uses mass one on the positive subgroup as in `PairedLocalMass`.

For rows with common root action, Levi subset and frame, `PositiveRow.Extension`
records the following data for a degree $n$ comparison.

* The residue cardinality changes from $q$ to $q^n$, the residue characteristic
  agrees, and the torus points satisfy `TorusFixedPoints` for $n$.
* The rational Levi characters persist in common torus coordinates, and the
  classes correspond bijectively with unchanged orders of the discriminants.
* For each class there are compatible translation lattices and a Frobenius lift
  on integral right cosets, preserving the extension weight and restricting it
  to the original weight. The coefficient group in `UnitCosets.Comparison`
  here is the whole of $\mathbb C$.

`PositiveRow.primeDescent` proves `PrimeDescent` for the row values when
these data exist for every sufficiently large prime $\ell$ with
$n=\ell^{2\varphi(m)}$ and fixed $m$. No data are required at the exceptional
indices. The argument is a consequence of the coset formula and the finite
orbit congruence, as follows.

1. `exists_fg_errors` uses `LocalLevi.exists_fg_weightedUnit` to replace the
   whole coefficient group by one finitely generated additive subgroup
   independent of the extensions. `Comparison.error` puts the difference of
   each pair of counts in $\ell$ times this group.
2. The compact quotient orders are congruent by
   `TorusFixedPoints.compactOrder_modEq`. The base order is positive, so
   `PrimeDescent.inv_nat` applies to their reciprocals.
3. Reindex the extension sum over the base classes. For each prime, retain
   only the discriminant elements and counts so obtained. Choose sequences
   of those elements and counts, with arbitrary values off the relevant
   primes. `PrimeDescent.sqrt_absoluteValue` handles the square roots of
   the absolute values, and the count congruence gives descent with
   denominator one. Multiply, sum over the fixed finite index set, and
   multiply by the reciprocal compact quotient order.
