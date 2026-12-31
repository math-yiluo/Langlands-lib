# A single normalization unit for the rational tensor diagram

In the diagram of AGIKMS, Theorem 6.5.1 (p. 114), write $V$ for the left vertical map, $V'$ for its translated counterpart, $R_2$ for the sorted arrow and $R$ for the maximal arrow. Write $T$ and $P$ for their compositions with the sorted and maximal identifications respectively. `WeylDiagram.UnitEquation` records naturality of both identifications, bijectivity of $R$ and $P$, and the following conclusion if $VT$ is nonzero.

There is a unique nonzero extension value $c$ at zero of the Arthur-over-Langlands ratio with

$$
P V f = c V T f, \qquad V' R_2 f = c^{-1} R V f.
$$

It also satisfies `OnImage` for the original bottom family. This tests its meromorphic continuation on the embedded maximal induction, with the same inverse scalar, by linear functionals in compact coordinates. Uniqueness of the value of a germ identifies the witnesses of the paired and unpaired conclusions. The maximal identification is a linear equivalence, so the paired map is bijective whenever the maximal map is bijective.

`FlagTorus.Frame.Rectangle.tensorEquation` implements this comparison for the rational flag series. `RefinedScale` requires a scalar denominator nonzero somewhere on the exponent line and agreement of the given fraction with the refined multiplier. `withBase_refined` verifies this after inserting a line fraction. `tensorImages` uses the two tensor factorizations and the regular direct family from the two reflection chambers. The maximal and refined comparison uses the same compact orbit mass, the common value of the inclusions and the lattice description of the compact. The specialization uses the regular presentations, local product tests, residual duality and the two squares proved by `TensorData.continued`.

This result is conditional on those input data, including the tensor tests, reflection data, fixed twists on the ray and scale compatibility. The nonzero test for $VT$ is separate from the two bijectivity assertions. No arithmetic value of the unit or realization for a specific packet is asserted here.
