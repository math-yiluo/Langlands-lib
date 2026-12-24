# The canonical global class

`CanonicalClassStatement` states the characterization in T. Kaletha,
*Global rigid inner forms* (2018), §3.5, Proposition 3.5.2, for the
inverse limit resolution in `AdelicComplex`.

For each number field $F$, fix lifts of the places and an admissible
exhaustive tower $S$ for these lifts. The assertion is that there exists
exactly one class $\xi\in H^2(\Gamma,P(\bar F))$ satisfying both of the
following conditions.

1. At each admissible index the image of $\xi$ is the distinguished
   finite rigid class attached to the arithmetic Tate components.
2. In $H^2(\mathbb A,T\to U)$ for $S$ the image of $\xi$ equals the
   image of the adelic cocycle assembled by Shapiro from a family of
   canonical local extensions, with the local minus-one convention.

The first condition is expressed at all admissible indices to specify
the same finite data independently of the tower. Under transition
compatibility, `BandH2.finiteCondition_iff` recovers the formulation on
the stages of $S$. The second condition uses equality modulo a single
compatible family of cochains in the adelic complex. This keeps the
inverse limit inside the cohomology construction.

The statement assumes neither transition compatibility nor the existence
of a lift satisfying the first condition. Its proof is left open.
