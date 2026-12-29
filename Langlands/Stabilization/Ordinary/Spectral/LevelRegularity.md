# Regularity on the local height domain

This module gives sufficient conditions on the local test in a lifting argument for Arthur, *A stable trace formula I*, §3, pp. 38–39, and the comparison of §6, pp. 88–89, (6.6).

Let $V$ contain all infinite places. For a function $p$ on the local height domain, `LevelRegularity.Regular` asks for two properties.

* All sufficiently small finite adelic elements whose $V$-coordinates belong to the local height domain fix $p$ on the right by those coordinates.
* At every $y$ in that domain, the function $a\mapsto p(\operatorname{insert}(a)y)$ on height-zero infinite points extends to a plot-smooth function on the infinite group. Here `insert` uses the components in $V$ of the adelic insertion of $a$.

If the extension by the outside unit is continuous, `slices` proves the corresponding norm-one slice conditions. For the finite part choose a compact open subgroup inside both the neighbourhood in the first hypothesis and the inverse image of the outside level. Its image in the adelic group and its image after retaining just the $V$-coordinates are compact subgroups and thus have height zero. Multiplication preserves membership in the local domain, and the outside unit is unchanged. For infinite translation the outside factor is constant since every infinite place lies in $V$. Multiply the given smooth extension by that scalar if the local point belongs to the domain, and use zero otherwise.

For $p$ the central projection of a compact continuous level function, `CentralLift.project_mem` and `CentralFibre.extend_mem` give the required continuity, equivariance and support. Under the connected reductive and smoothness hypotheses, closedness of the adelic height domain and Haar measure on the central kernel, `lift` now applies `Slices.lift`.

Finally `KernelRank.Factors.of_regular` uses the compact coefficient bounds and averaging in `Factors.realize`. It obtains the mixed-kernel realization under the compact compatibility, measure and admissibility hypotheses, assuming these two regularity properties for each projected two-sided convolution. Verification of those properties for particular factors is separate.
