# The value lattices of finite separable root fields

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Fact 6.5.1, printed p. 230 (PDF p. 261), uses the positive generator
\(v_a\) of the root field's value group, for the valuation extended
from the base field. The unitary cases are distinguished by the
ramification index of a separable quadratic step between root fields.
Section 7.9.2, printed p. 275 (PDF p. 306), uses this same extension
of the base valuation when comparing apartments.

Let \(k\) have a surjective integer valuation \(v\) with Henselian
valuation ring, and let \(L/k\) be finite separable. The unique real
additive prolongation `henselianSeparableAddValuation` agrees with
the integer additive order on \(k^\times\). Its nonzero-argument
values lie in \([L:k]^{-1}\mathbb Z\) and include one. The least
positive attained value generates that subgroup. Integer powers of a
field element attaining it realize every multiple. This gives
`henselianValueStep` and `henselianValueStep_spec`, which identify the
whole finite value set with the lattice of multiples of the step.
For a root field this step is the \(v_a\) used in the jump formulas.

`henselianRamificationIndex` is the positive integer \(e\) such that
\(e\) times the extended step is one. The normalized base group is
\(\mathbb Z\), so its subgroup index in the extended value group is
exactly \(e\). An additive valuation with unit step over \(L\) is
obtained by multiplying all finite values by \(e\).

For a tower \(k\subset E\subset L\) of finite separable extensions
with \(L/E\) separable quadratic, `quadraticBaseValueSet_eq` reads the
base values of the quadratic step in the same normalization over
\(k\). The embedding \(E\to L\) preserves the prolonged value. Thus
the step of \(E\) is a positive integer multiple of the step of \(L\).
The norm of a generator over \(L\) has value twice the step of \(L\),
since the quadratic conjugation preserves the valuation. This
positive integer multiple therefore divides two.
`exists_quadraticRootFieldRamificationIndex` gives the two resulting
cases for the ratio of the actual value steps. The argument applies
with imperfect residue fields and in either characteristic.
