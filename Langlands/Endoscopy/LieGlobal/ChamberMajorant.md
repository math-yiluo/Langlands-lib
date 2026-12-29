# Uniform summable domination in a torus chamber

`ChamberMajorantStatement` isolates the analytic estimate behind
Waldspurger, *Le lemme fondamental implique le transfert* (1997),
§10.8, pp. 220–223, especially (2)–(3). Its form is adapted to integration
on a quotient of finite volume.

Let $k$ be a number field and $\Psi$ a complex test on adelic rows of
length $n$ satisfying `IsRowDominated`. This means that a common nonzero
integer of $k$ clears the finite denominators on its nonzero set and that
it decays faster than any inverse power of the archimedean norm.
For $x\in\mathbb R^n$, `chamberRow` takes a rational row $C$, scales each
archimedean coordinate $i$ by $e^{x_i}$, leaves the finite coordinates
unchanged, and then multiplies on the right by $q\in\mathrm{GL}_n(\mathbb A_k)$.

Fix a compact set of such $q$, a real $A\ge 0$ and a natural number $D$.
The condition `controlledWeights` on $x,C$ requires that for every $i$
with $C_i\ne 0$ there is a $j$ with $C_j\ne 0$ and
$$e^{-x_i}\le A(1+e^{x_j})^D.$$
There is a single nonnegative summable function of $C$ bounding the
absolute value of $\Psi$ at `chamberRow` for all $x,q,C$ as above
whenever a nonzero value implies this condition. The zero row is included.

The motivation for the condition is that a nonzero negative root
component covering a large simple root gives expansion under the inverse
torus action. All possible contractions are then bounded by powers of
such expansions, with constants depending on the chamber. The statement
keeps this weight condition explicit. It does not assert the geometric
implication from elliptic support or integrate the sum.
