# Testing the reordering arrows by scalar integrals

In Step 5 of AGIKMS, Theorem 6.5.1, pp. 117–118, one compares
reordering on the two sides of the identification. The following
criterion applies when the reordering integrals converge.

`StandardIntegral.value_iff` characterizes a vector \(y\) at the
identity of the target induction. For every smooth functional \(\ell\)
on the inducing representation one tests
\[
  \ell(y)=c\int \ell\bigl(f(w^{-1}n)\bigr)\,d\mu(\dot n).
\]
The integration is over the left quotient of the target radical by
its intersection with the conjugated source radical. The realization
of the standard integral gives descent to this quotient, integrability
and the value for the scaled Weyl operator. The proof evaluates the
descended function on a representative of each class. Separation by
the smooth dual for the closed Levi gives the converse.

`MatchedReorder.ofCoefficients` constructs the reordering tests from
two such identities with a common measure and multiplier and two
identities for the action of the extension on section values. It uses
the supplied four changes of coordinates. At the ordered pair of
parabolics under consideration the common-Levi operator is the
unscaled standard integral, and the translation carries the entire
multiplier. The auxiliary family is extended by zero elsewhere. No
multiplicativity or normalization on other pairs is asserted.
