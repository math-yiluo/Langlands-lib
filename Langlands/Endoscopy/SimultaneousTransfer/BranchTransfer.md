# Simultaneous matching on tests and on orbital classes

This is a conditional realization of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.4.11(i) pp. 95–96, using I.4.2 pp. 76–78, I.4.9 pp. 91–92 and I.4.12 pp. 96–101. The matching equations use the measured rows of I.2.4 pp. 34–35. They include the normalized transfer factors, determinant and the inverse index for the neutral centralizer convention. Auxiliary functions transform under the inverse central character.

## Hypotheses

Work over a nonarchimedean local field of characteristic zero with a `LocalFamily`. The row laws are obtained from `normDensity`. `EllipticBranches` requires a locally compact, Hausdorff, zero-dimensional chart, coherent source measures, compatibility of the given symmetries, factors and Levi occurrences, cycle tests at the essential source points and two local constructions.

* `cover` supplies the regular covers or local descent data of `LocalMatching.Parameters.Covered` for the individual forward transfers.
* `patches` supplies `ClassChart.BranchPatches` for the reverse germs. This uses interpolation of relative characters and closed families of matching branches or a centralizer calculation with Fourier comparison, dense visible rows and regular extensions. The reverse construction is independent of the forward transfers.

`BranchTransfer` requires these inputs on the ambient family and on the families at representative proper Levis. It also requires the Levi towers, their source and target charts, patches for extending the elliptic source data and `LeviRows` identifying the occurrences with the respective Levi calculations. Each embedding retains its own conditions. Existence of this input for a general twisted group is a separate problem.

## Passage to classes

`EllipticBranches.data` derives the inversion blocks from the cycle tests and both sets of germs from the local constructions. `lower` transports the individual transfer existence results from the representative Levi families. `pieces` uses their induced actions for detection and lifting of the proper pieces. Semisimple descent and the source patches supply the source grading. Target incidence supplies the leading term condition.

`range` applies `localRange` to the resulting grading and local comparison. It gives both the full simultaneous image and its elliptic projection. `image` combines this with `localInjectivity` using inversion and `localCuspidal` using gluing. Determination supplies uniqueness, giving `nonarchimedean`. The induced `equiv` identifies the source orbital quotient with the simultaneous submodule. `constant_term` reads each proper coordinate as the corresponding transfer of the source constant term.

## Passage to functions

For a compatible family of auxiliary tests, `matches_iff` identifies the equations `matchesTests` on strong top rows with equality of all stable classes to the image under `equiv`. It uses determination on each top space and injectivity of projection. The linear maps `forward` and `backward` use algebraic choices of representatives on the two sides. Their matching properties hold for all tests in their domains. They need not be inverse operations on representatives.

`shared_constant` takes a source test and any compatible tuple matching it on the top rows. For a fixed proper Levi it takes one Schwartz–Bruhat representative given pointwise by the parabolic integral. The class comparison and the lower matching laws prove all the equations over this Levi with that same representative.

`range_on_tests` starts with an arbitrary tuple of auxiliary functions. Compatibility is equivalent to existence of a single source test satisfying `matchesTests` and `matchesProper`. In one direction apply `backward` and `shared_constant`. In the converse, top determination gives equality with the transferred class at every top index. On a proper index the prescribed parabolic formula identifies the Levi test pointwise, and lower determination gives equality at that index. The family is therefore simultaneous.

`source_eq_iff` detects equality of source classes by the top matching sums. Finally `cuspidal_iff` uses the degree-zero filtration criterion and separation on the stable quotients. For a compatible matching tuple the source class is cuspidal exactly when every proper coordinate has zero stable orbital values.
