# Powers of units congruent to one

This module collects ring-theoretic facts about a ring map \(f : A \to B\)
with nilpotent kernel \(J\); the first three also assume \(f\) surjective.

- `isUnit_of_map_isUnit_of_nilpotent_ker`: an element of \(A\) whose image in
  \(B\) is a unit is itself a unit.
- `existsUnique_simpleRootLift`: a simple root in \(B\) of the image of a monic
  polynomial over \(A\) lifts uniquely to a root in \(A\). The proof uses the
  standard étale algebra obtained by inverting the derivative of the polynomial:
  formal smoothness lifts the root along \(f\), and formal unramifiedness gives
  uniqueness.
- `existsUnique_unitPowLift`: applying the simple-root lift to \(T^h - v\) at the
  root \(1\) gives unique \(h\)-th roots of units congruent to \(1\), when \(h\)
  is invertible in \(A\).
- `unit_pow_primePow_eq_one`: if an integer \(p\) vanishes in \(B\), then Taylor
  expansion at \(1\) shows that the \(p\)-th power map takes \(1 + J^k\) into
  \(1 + J^{k+1}\) for \(k \ge 1\). Hence, if \(J^{n+1} = 0\), every unit \(v\)
  of \(A\) congruent to \(1\) satisfies \(v^{p^n} = 1\).

These facts feed the nilpotent step of the specialization argument in
`NilpotentPicardTorsion` and `NilpotentGlobalUnits`.
