# Graph coordinates for scalar extensions by split square-zero rings

The scalar extension of a module to a trivial square-zero extension has a
constant part and a part in the tensor product with the square-zero coefficients.
The latter is the kernel of reduction and equals the ideal times the extended
module. Multiplication by a scalar on this part acts through its residue.

The equivalence `SquareZeroTensorGraph.equiv` applies the graph calculation for
complemented submodules to a pair of constant scalar extensions. It restricts
an ideal-valued graph map to the first factor's constant generators. The inverse
extends this restriction by linearity in the square-zero ring. Membership in
the resulting graph is the equation of the second coordinate with the image of
the reduced first coordinate.

For any linear map of coefficient modules, the induced map of constant modules
fixes the reduction and acts on coefficient tensors through the given map.
The span of the image of a graph over the new ring is therefore the graph with
the new coefficients. The reverse inclusion follows because the graph vectors
over constant first coordinates generate the graph as a module.

These are split coordinates for a Hodge summand as in Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, 14 March 2021 revision,
Corollary 2.2.4.8, printed p. 157 (PDF p. 185).
