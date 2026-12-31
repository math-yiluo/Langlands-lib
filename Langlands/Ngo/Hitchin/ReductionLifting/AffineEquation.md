# Solving affine-linear equations by faithfully flat descent

This is an elementary module argument for the equations on square-zero lifts. Suppose that the domain and codomain of a linear map over a commutative ring $R$ are extended to a faithfully flat algebra $B$, and the extended map agrees with the original on generators. In `solve_linear` the obstruction to solving $d(x)=z$ is the class of $z$ in the cokernel. The map to the extended cokernel kills the image of the extended linear map, as is checked on generators. Hence a solution over $B$ kills the obstruction after tensoring. Faithful flatness gives injectivity on the cokernel and thus a solution over $R$.

`linearPart` subtracts the constant term of a function preserving binary linear combinations relative to its value at zero. `solve_affine` applies the linear result to this map with right side the negative of the constant term. The argument descends existence and does not prescribe which solution is obtained after extension.

`baseChange_pushout` uses the tensor product equivalence for a pushout of commutative rings to view extension of an $A$-module to $B\otimes_R A$ as extension of the underlying $R$-module to $B$.
