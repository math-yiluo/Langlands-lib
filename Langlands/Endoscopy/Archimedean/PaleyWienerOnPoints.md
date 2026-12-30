# The induced trace criterion on rational points

`PaleyWienerOnPointsStatement` specializes the orbital quotient criterion to the trace map of MW IV.1.4, p. 433. It is a reduction derived from that formulation. The base is an `RCLike` field. `SourceData` supplies the connected reductive group hypothesis, a twist of finite geometric outer order, Haar measures and the continuous character, which must have norm one. A real reductive group structure of inner type on the group of points supplies the Lie chart. The invariant quotient uses `ArchIntegrals.invariant` with neutral centralizer data and convergence of the source integrals.

For a finite family of `LeviTraceData`, let $T$ denote the map of distribution characters evaluated on imaginary twists. The assertion includes existence and uniqueness of $T$. Let $U$ be its expression on group tests in the left chart based at $1$ of `rationalTwist`. Both orbital integrals and traces use `D.dg`.

For any continuous linear action of a finite group (each group element acts by a continuous linear equivalence), the following conditions together are equivalent to the existence of a unique complex linear homeomorphism from the invariant quotient onto the fixed Paley–Wiener space whose values on the imaginary axes give $U$.

* A test has vanishing induced traces on all these axes exactly when all its normalized regular twisted orbital integrals vanish.
* The image of $U$ equals the image of restriction of the fixed space to those axes.

The choice and exhaustiveness of the Levi and elliptic indices, the infinitesimal character sizes and the identification of the action with Weyl transport are separate issues. The criterion does not assert either algebraic condition for arbitrary choices.
