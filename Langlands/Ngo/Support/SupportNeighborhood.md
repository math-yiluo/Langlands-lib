# Stalks on a dense open of each support

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.6.4 and 7.7 (pp. 127–129), the induction on supports examines ordinary stalks of perverse summands near the generic point of a fixed support. `SupportNeighborhoodStatement` isolates the choice of an open for this examination. It applies over a finite field or its algebraic closure, with $\ell$ invertible, and uses the finite support set, exact support sums and occurrence equivalences of `SupportPartitionStatement`.

For each occurring support $Z_i$ there is a generic point $x$, a natural number $z=\dim Z_i$ and an ambient open $U$ containing $x$. For every $y\in Z_i\cap U$, the following hold.

* The direct sum over the perverse index $n$ of the ordinary stalks in degree $-z$ of $B_{i,n}$ is nonzero.
* The $n$th summand of this row is nonzero precisely when $n$ belongs to the occurrence set of $Z_i$.
* In any other ordinary degree, a nonzero stalk of $B_{t,n}$ requires $Z_i\subsetneq Z_t$.

These are the conditions `SupportRowAt`. On the support of a simple perverse sheaf the shifted lisse description gives concentration in degree minus the dimension on a dense open. One can intersect these opens because only finitely many perverse degrees and simple summands contribute. The closed supports that do not contain $Z_i$ can all be avoided after shrinking. The assertion leaves the exterior action and freeness on larger supports to separate arguments.
