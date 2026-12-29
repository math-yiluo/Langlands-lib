# Generation on the shifted duals

Fix the moment degree \(j\) and put \(y=x+\delta_j\). The proof of
`jacquetMomentGeneration` works with the duals at \(y\) over the
unshifted convergence cone \(C_s\) in \(x\).

First consider scalar functions on \(C_s\) admitting a continuation
in \(y\) on \(C_t\), with agreement when \(x\) is sufficiently deep.
One adds two such functions by taking the maximum of the two bounds
for agreement. One can also multiply by any entire scalar function
of \(y\), since its restriction to each affine complex line is analytic.
By induction on `FlatCombination`, a `ShiftedContinues` family paired
with any such combination has this scalar continuation. The base case
uses transitivity of flat transport through zero.

The continuable families form a complex subspace \(S\). Define
\[
  (A(Z)L)_x(F)=-L_x(d\pi_y(Z)F).
\]
Real linearity in \(Z\) follows from `indLie`, and the minus sign
gives the Lie bracket identity by `indLie_bracket`. The derivative
of a flat section is a flat combination by `FlatCombination.derivative`,
so \(S\) is stable under every \(A(Z)\).

For the ordered list of homogeneous vectors use the character
\(-\psi\) on the dual. The ordinary equations in `JacquetMomentSpaces`
then say exactly that the joint kernel in the prescribed invariant
subspace belongs to \(S\). For a word \(l\), evaluating its twisted
product on a section gives \((-1)^{|l|}\) times the original form
on the reversed product of the section operators
\(d\pi_y(X_i)-\psi(X_i)\). The proof uses induction, appending one
letter to the reversed list. Reversal preserves total weight, so
`jacquetMomentVanishing` kills all words above a fixed weight on each
moment family. `gradedWhittakerGeneration` puts these families in \(S\).

Finally, for sufficiently deep \(y\), \(x=y-\delta_j\) lies in both
the convergence cone and the cone of agreement for the chosen profile.
This uses finiteness of the positive root set and uniqueness of the
trace dual of a root. The integrability conclusion of
`jacquetMomentVanishing` now gives the full moment hypothesis of
`jacquetMomentShift`. Applying that theorem and `scalarJacquetGluing`
yields the asserted entire family.
