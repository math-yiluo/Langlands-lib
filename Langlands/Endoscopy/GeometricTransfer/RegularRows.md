# Reading regular transfer blocks from matching coefficients

The forward and inverse relations in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.9, use matrices indexed by rational classes and endoscopic rows. `Matching.Enumerates` is a criterion for identifying such a matrix with a matching problem in the same Haar coordinates. It requires distinct source indices $p_i$, coverage of the support of the row, and equality of its coefficients at $p_i$ with

$$M_{ji}=r_j\Delta_{ji}/n_i.$$

Here $r_j$ is `root`, $n_i$ is `index`, and the matrix is a `FiniteBlock`, so nonvanishing, equal sizes and separation by translations are part of the data.

`Enumerates.coeff_eq` writes the finitely supported coefficient function as a sum of singletons. At a listed index only its own term contributes by injectivity. At any other index the row and all terms vanish by coverage. Applying the orbital linear combination proves `Enumerates.row`. Every quotient element has a test representative, so `Enumerates.eval` gives the forward formula for any map realizing the matching equations.

For `RealCusp.Coordinates`, `Enumerated` imposes this test on all rows using the same representative columns over each fibre. This implies the forward hypothesis `Rows` used in elliptic inversion. `recover_of_enumerated` applies the left inverse of the block, recovering each representative orbital value of an arbitrary source test from the transferred family. The enumeration and normalization conditions themselves require information about the specific matching problem.
