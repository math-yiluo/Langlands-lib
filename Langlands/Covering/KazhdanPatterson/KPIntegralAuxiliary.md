# Two finite auxiliary places with integral trace ratios

`KPTraceCoverData.integralAuxiliary` proves
`KPTraceCoverData.IntegralAuxiliaryStatement`. Let $K$ be a number field
with a primitive $n$th root of unity, $n>0$, and take adelic comparison
data `KPTraceCoverData` for rank $m+1$ with $m>0$. Outside any finite set
of finite places one can choose two distinct places with the following
properties, expressed by `IntegralAuxiliary`.

* The absolute value of $n$ is one.
* There is an irreducible square integrable supercuspidal linear component
  with trivial scalar character and a splitting datum for the specified
  local cocycle.
* At its associated trace place there is a pair of tests satisfying
  `KPTracePlace.IntegralPair`. In particular the normalized linear trace
  is nonzero and every covering constituent trace is a nonnegative integer
  multiple of this trace.

## Proof

At each place where $|n|_v=1$, choose the splitting supplied by the adelic
cover data, a uniformizer and a nontrivial residue additive character.
`kpAffineUnitTrace` gives the required linear representation and evaluates
its affine trace for every Haar measure. Use the measure from the local
trace place, transfer the absolute value condition to the completion by
`kpFiniteAuxiliary_abs`, and apply `kpAffineIntegralPair`.

The condition on $n$ holds at all but finitely many finite places and
there are infinitely many such places in total. Choose a place outside
the given set and repeat after adjoining the first choice to the set.
