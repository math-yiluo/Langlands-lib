# Inertia on the adjoint logarithmic periods

This module gives a local criterion for the reference scalar in the absolute transfer calculation of Moeglin–Waldspurger I.6.3 (13), used in Waldspurger §5.4. It deals with the arithmetic scalar obtained from the continuous Galois class. It separates the fixedness of the particular logarithms occurring in the cup from the stronger assertion that every logarithm is fixed.

## Detection by geometric torsion

Let $q$ be the residue cardinality, $\Omega=F^{\mathrm{sep}}$, and $\sigma$ an inertia element. For arbitrarily large $m$ the automorphism $\sigma$ fixes all $m$th roots of unity. Indeed one can take $m=q^r-1$ with $r$ sufficiently large and use the unramified integers theorem for roots of unity. Suppose the scalar period $1$ acts by the identity on $\Omega^\times$. Two periods differ by an integral power $k$ of that distinguished period. If their evaluations agree on all these roots of unity, choose $m>|k|$ and evaluate on a primitive $m$th root. Then $m$ divides $k$, forcing $k=0$. This is `PhaseCoordinates.detect`.

For an extending maximal torus, `ExtendsTorus.fixed_torsion` transports the scalar fixedness test to torus points of order dividing $m$. Characters descend to the maximal unramified extension and separate the geometric points, as in `ReferenceInertiaSigns`. Applied to simple coroot values on the pinned geometric torus, this tests every simple root of an adjoint logarithmic period. The first normalizer word is assumed trivial at the inertia element. The equivariance of the left period evaluation and the scalar fixedness test then give equality of each simple root before and after the action. `IntegralChart.Model.fixed_period` concludes by separation in the adjoint torus.

Assume also that the dual cochain is trivial at this element. The cycle identity shows that any logarithm of the adjoint point is moved by a period. This period is fixed by the preceding theorem. Iterating the element gives successive powers of the same period. The logarithm orbit extends locally constantly to the compact absolute Galois group, so two powers coincide. The logarithm coordinates have no torsion, and `fixed_log` follows.

## A criterion on the chosen lifts

`WordPair.FixedLogs` asks for triviality of the geometric and dual cochains on inertia and fixedness of the chosen normalized logarithms of the dual cochain values and the dual point. The normalized lift is constant under left and right multiplication of its argument by inertia. Substitution in the two coboundary formulas now gives trivial cup values on both kinds of mixed inertia pairs. With the unit tests `IntegralAt` on Frobenius, `FixedLogs.continuous_zero` applies the continuous unit norm calculation to kill the class. Finally `shift_scalar_of_fixed` allows these tests after geometric translation by using invariance of the continuous class under a geometric boundary.
