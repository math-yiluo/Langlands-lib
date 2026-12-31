# Continuation from convergence of the derived forms

`derivedJacquetContinuation` proves `DerivedJacquetContinuation`. It supplies
the invariant spaces in `JacquetMomentGeneration` using weighted Jacquet
expansions. The common cone in the hypothesis is used for the ordinary
Whittaker forms in the derived span. The other densities in the proof can
have convergence thresholds depending on the expansion.

## The shifted spaces

Write $t$ for the given cone threshold and $y=x+\delta_j$ for the shifted
parameter. The empty word gives convergence for $\omega$ on the cone of
depth $t$. Choose the grading of `jacquetGradingIntegration`. In degree $j$
take the space of families $L_x$ of continuous linear functionals on the
smooth induction at $y$ for which some $T$ in `jacquetExpansions` satisfies
$L_x(F)=T(y,F)$ for all $x$ in the cone. Addition and scalar multiplication
of the expansions give the submodule operations.

For a nilradical coefficient $e$, compose the convergent integral at $x$
with `momentMul` by $e$. Both maps are continuous. The resulting family is
the required moment, and its expansion uses the empty word, coefficient 1
and weight $e$. This weight belongs to the adjoint coefficient algebra.
Continuity of `indDerivative` and `jacquetExpansionStability` give invariance
under the Lie action on the argument.

## Densities and ordinary Whittaker families

`density_of_expansion` uses induction on the span. For a generator with
entire coefficient $a$, weight $f$ and word extension $\eta$, use the kernel

$$K(y,n)=a(y)f(n^{-1}w_0)\eta.$$

Its value at 1 has the required finite dependence on the parameter. Its
restriction to smooth vectors there belongs to the derived span. The weight
is continuous, and `jacquetWordBounds` supplies integrability on a deeper
cone. For addition intersect the two cones by taking the larger threshold
and use additivity of absolutely convergent integrals. Scaling the kernel
handles scalar multiplication. The same word bounds give continuity on
smooth vectors at 1 for the entire derived span. Finally `exists_cone_sub`
transfers the threshold in $y$ to one in $x$.

For a family satisfying the infinitesimal Whittaker equations, the grading
integrates these equations to the character law at every $x$, using the
continuity in the definition of the space. `jacquetDensityContinuation`
then gives scalar continuation on the common cone for every flat profile.
This verifies the last hypothesis of `jacquetMomentGeneration`, which yields
the entire Jacquet family.
