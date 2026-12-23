# Nonstandard kernels at an arbitrary prescribed place

`NonstandardKernelStatement` is the proposed nonstandard analogue of the
implication in J.-L. Waldspurger, *Le lemme fondamental implique le transfert*
(1997), §§1.2–1.4, pp. 155–156 and §10.4, p. 216. It is a derived statement.
The 1997 paper treats ordinary endoscopy. The triple, centralizer measure
comparison and unit comparison here come from Waldspurger, *L’endoscopie
tordue n’est pas si tordue, intégrales orbitales* (15 May 2006), §§1.7,
3.10 and 4.10, especially p. 52.

The sole premise is the rank-uniform local
[`NonstandardUnitStatement`](../Nonstandard/UnitTransfer.md). Its
restrictions on residue characteristic, scales, integral models and ambient
volumes belong to the unit comparison. The conclusion `NonstandardKernels`
applies to every ordered triple over any characteristic-zero
nonarchimedean local field, with no such restrictions. It quantifies over
both groups, a common nontrivial unitary additive character and kernels
satisfying [`NonstandardCompatible`](../LieKernel/Analysis.md). This
requires the kernel axioms, identification of the invariant forms and
compatibility of the Cartan measures at corresponding regular elements.

The conclusion at these data is precisely
[`NonstandardComparison`](../LieKernel/Comparison.md). For each regular
toral parameter whose two stable classes have rational points, both admit
finite transversals. For all such transversals and every corresponding
second pair \((z,w)\) it requires

\[
  \gamma_1\sum_x \widehat i_1(x,z)
  =\gamma_2\sum_y \widehat i_2(y,w).
\]

The sums are over rational orbits in the respective stable classes, with
no ordinary transfer factor. An inverse ordered triple may itself be used
as input. This file states the implication. It neither constructs an
inverse triple nor presupposes transfer of general test functions.
