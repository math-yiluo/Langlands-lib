# Normalized real induction after induction in the zero Levi

Let $i$ map a pair $B$ to the zero Levi pair of a real parabolic $P$.
An element of the pullback Lie algebra consists of a pair $(Y,X)$ with
$i(Y)$ equal to the zero Levi projection of $X$. For a $B$-module $W$,
`normalizedPull` has the same compact action and Lie action
\[
    (Y,X)\cdot w = Y\cdot w + \operatorname{normalizedShift}(\nu)(X)w.
\]
The scalar summand kills brackets and is invariant under the compact group.
Expansion of the commutator gives the Lie representation identity. The shift
vanishes on the section, hence on the tangent vectors of the pullback, so the
differential agrees with the prescribed Lie action. On the section one
recovers $W$, and on the kernel one has precisely `kernelWeight`.

For geometric $i$ and tangent curves of $B$ based at the identity,
`derived_normalizedPull_iff` applies `derived_coefficient_iff` with this
explicit input. If the derived value on the zero Levi is the Harish-Chandra
module of an admissible Hilbert representation, `derived_normalizedPull`
then applies `derived_realParabolicInducedHC`. This realizes the
Harish-Chandra module of normalized induction as a derived right adjoint
along the composite in the same degree.

In `cuspidal_derived` the map $i$ is the standard map of a theta-stable
parabolic in the zero Levi. Its standard induction is a single derived right
adjoint by `isStandardInduction_iff_derived`. The composite map is
`cuspidalMap` and the new input is `cuspidalInput`, obtained by applying the
normalized pullback construction to the determinant-twisted standard input.
These are internal constructions for comparing two orders of induction.
