# Common cuspidal values at a bounded Hecke type

Arthur, *The Endoscopic Classification of Representations*, §3.5,
pp. 158–159, isolates the contribution of a single Levi, uses sections
at a preassigned Hecke type and chooses equal values at the various
occurrences of an elliptic triple before (3.5.8). `CuspidalSectionsStatement`
gives a criterion for the separation hypothesis of `LocalCuspidal` in
terms of ordinary quotients and multipliers on twist parameters.

## Ordinary classes and compatibility

`Rows.Quotients` specifies a kernel on each test space. The intended
quotient records ordinary invariant orbital integrals. Stable evaluations,
the reference traces and the traces of the various occurrences after
descent must factor through it. These factorizations use the given Haar
measures and lifted intertwining operators. The occurrences are read
before insertion of the positive embedding weights \(\gamma\).
Each allowed class admits a representative within a common bound on
left and right compact coefficients. A subspace of tuples of stable
values describes the compatibility condition, with a forward image
hypothesis that each such tuple comes from a single source test.

For a reference orbit \(o\) over \(M\), `CuspidalChart` supplies a space
of functions supported over \(M\). The extension hypothesis requires
allowed ordinary classes with compatible stable values and the same
prescribed values for all occurrences and the reference traces over
\(M\). The space contains a function nonzero at \(o\).

## Multipliers

Let \(C_t\) be the finite set of twist points representing the orbit \(t\)
in this chart. The set \(C_o\) is nonempty and disjoint from each \(C_t\)
for other orbits in the support of the chosen function over \(M\).
A complex algebra of functions on the point space separates individual
points. For each element \(f\) of the algebra, multiplication by
\[
 t\longmapsto\sum_{p\in C_t} f(p)
\]
preserves the space of cuspidal functions. The sum counts each point
once. There is no division by an orbit or stabilizer order.

The first conclusion separates two disjoint finite sets by such sums.
The second gives `Rows.Separates`, including simultaneous realization by
bounded compatible representatives, when these charts exist at every
orbit. Establishing the quotient image, the extension of cuspidal
functions and the multiplier action in individual Paley–Wiener spaces
remains an input.
