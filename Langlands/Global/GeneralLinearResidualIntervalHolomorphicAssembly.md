# Holomorphic regrouping on an interval slice

The difference between the number of difference-one pairs and the
number of equality pairs is at most one. A positive difference
occurs precisely when the intervals are linked in the specified
orientation. `intervalCoordinatePairs_poleOrder` expresses this
as a natural-number pole order.

`exists_regroupedIntervalHolomorphicExtension` uses a holomorphic
cleared permutation sum. The sign under each equality transposition
forces the cleared sum to vanish on the equality hyperplane. The
coordinate labels for distinct equality pairs are disjoint, so
each equality form has a unit direction tangent to every other
equality hyperplane. Holomorphic division therefore removes the
product of all equality factors. On the aligned interval slice
each equality factor and each difference-one factor restricts to
one common form. The counts leave a holomorphic extension across
its zero, after multiplication by the form in the linked case.

This is the analytic and combinatorial step after the Weyl sign
cancellation in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
§III.2, pp. 653–656 (`moeglin-waldspurger-1989-residual-spectrum`).
The holomorphic cleared extension and the pairing of the actual
Weyl terms by their negatives are the inputs to this step.
