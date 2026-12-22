# Interpolation through standard characters

Arthur, *The endoscopic classification of representations*, §3.5, pp. 154–156, (3.5.3)–(3.5.6), distinguishes the standard characters from irreducible characters in the nontempered case. In the argument on pp. 163–164, (3.5.12), one wants to prescribe the lifted characters on finitely many outer orbits. See also Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §4.3, pp. 99–100, (4.3.31). `StandardTraceInterpolationStatement` gives a criterion for this local step which applies also to compact-finite tests at an infinite place.

Take an ordinary test subspace $U$ and the integrated Hilbert space actions of finitely many representations on $U$, all for the same Haar measure. `TestIdeal` maps $U$ linearly into a unital complex algebra with image a left ideal. For example one can use the unitization of a convolution algebra of tests. A `TestCore` is an embedded simple module for this algebra, with the test actions intertwining under the embedding. Each test takes the whole Hilbert space into a finite-dimensional part of the core. Some test acts nontrivially on the core.

`StandardTraces` requires pairwise inequivalent cores and the following data for the standard characters. Each label $a$ in each of the [essential blocks](LocalTraceInterpolation.md) has a distinct irreducible head $j_a$. The standard character is
$$
 \rho_a(f)=\sum_j m_{aj}\operatorname{tr}\pi_j(f).
$$
The multiplicities are natural numbers with $m_{a j_a}=1$. Every other constituent with nonzero multiplicity has strictly smaller weight. This is the composition-factor direction of the unitriangular change of basis on p. 155. Over a finite set of rows the strict order can be recorded with real weights.

For a lift $r$ use $\sum_a \operatorname{tr}_a(r^{-1})\rho_a(f)$ within its block. The inverse matches the dual action with inverse central character. `Realizes` requires the normalized average of $f$ under a nonempty finite list of automorphisms to belong to the symmetric test space $Q$, and each lifted trace on that test to be the corresponding normalized average of these rows. All rows used at a given index must lie over it. Thus repeating a row for its stabilizer does not alter the prescribed value.

The inputs are [finite-rank separation on simple modules](../Spectral/FiniteRankSeparation.md) and the finite group interpolation in `LocalTraceInterpolationStatement`. The first conclusion prescribes all irreducible traces on one test in $U$. The second prescribes all standard traces on one such test. Under `Realizes` the last prescribes all the specified lifted traces on a single test in $Q$. The construction of the modules, their multiplicities and the averaged character identity are hypotheses for the family under consideration.
