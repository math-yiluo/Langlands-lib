# Extending an opposite Borel by the negative grading spaces

Fix a `SymmetricWeightBasis` $S$ with smaller algebra $Q$, split Cartan $H$
and left basis $B$. A `GradingChamber` requires $Y\in H$ real-regular.
Every left weight strictly negative at $X\in H$ must be strictly negative
at $Y$, and every left weight nonpositive at $Y$ must be nonpositive at
$X$. Throughout, signs refer to real parts. Define `negativeAlgebra` as
the span of the left basis vectors nonpositive at $Y$ and the right basis
vectors strictly negative at $X$.

`bracket_span` proves closure under brackets and vanishing of the Cartan
projection on brackets. By bilinearity it suffices to examine a nonzero
coordinate in a bracket of selected basis vectors. Its weight is the sum
of the two input weights. If it is strictly negative at $X$, the chamber
conditions give the claim for either block. Otherwise both inputs are in
the left block, since their weights are nonpositive at $X$. The bracket
lies in the image of $Q$, so its coordinate is also on the left. Its
weight is nonpositive at $Y$. Equality would force both inputs to have
zero weight by regularity, so they would commute in the Cartan. Thus all
surviving coordinates have nonzero weight and project to zero.

`negative_mem` expands an eigenvector of $\operatorname{ad}(jX)$ of
strictly negative real eigenvalue in the span of basis vectors with this
eigenvalue. All are selected and project to zero. `cartan_mem` and
`opposite_mem` give inclusion of the image of the opposite Borel. In the
other direction `split_of_zero` shows that if all strictly negative right
coordinates of an element of the algebra vanish, its support lies in the
selected left block. Each such left vector comes either from the Cartan
or from `positiveRootSubmodule H (-Y)`. Linear extension gives a splitting
with Cartan component `S.proj`.

This is an internal weight-space calculation for the endpoints of an
`OppositeFlag`. It uses the eigenvector span lemma from
`LieWeightCenterProjection` and the projections from `VoganLieSymmetric`.
