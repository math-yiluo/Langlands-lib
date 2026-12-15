# Bounding the degree of a finite completion

`Langlands.Endoscopy.Weighted.localDegreeBound` proves `LocalDegreeBoundStatement`
from `Langlands.Endoscopy.Weighted.FiniteExceptions`. For every number field $k$
and finite place $v$ of residue characteristic $p$, it gives
\[
  [k_v:\mathbf Q_p]\le [k:\mathbf Q].
\]

Let $r$ be `rationalPlace v`, the place of $\mathbf Q$ below $v$, and let
$F$ be the completion of $\mathbf Q$ at $r$. For each place $q$ above $r$,
write $d(q)=[k_q:F]$ using the completion map $F\to k_q$.
The proof pairs $v$ with `liesOver_rationalPlace v` to obtain the index
$w$ in `FinitePlacesAbove k (rationalPlace v)`.

To identify `completionDegree v` with $d(w)$, use the inverse of
`Rat.HeightOneSpectrum.adicCompletion.padicEquiv r` on the scalar fields
and the identity on $k_v$. The action `padicAlgebra v` is defined by the
composite $\mathbf Q_p\to F\to k_v$, so the compatibility of the two
algebra maps holds by definition. Mathlib's `Algebra.finrank_eq_of_equiv_equiv`
therefore gives the equality of dimensions.

Since all the degrees are natural numbers, `Finset.single_le_sum` gives
$d(w)\le\sum_{q\mid r}d(q)$. Applying
`Langlands.Global.AdelicFunctoriality.finiteLocalDegree_sum_le` at $r$
for $k/\mathbf Q$ bounds this sum by $[k:\mathbf Q]$. This argument
applies to ramified places and requires no Galois hypothesis.
