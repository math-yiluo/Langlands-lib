# The unipotent section of the descendant

Arthur, *A stable trace formula II*, §1, pp. 12–14, uses the unipotent
factor in the centralizer of the semisimple part. For the quarter turn in
one factor of $\mathrm{SL}_2\times\mathrm{SL}_2$ the model for this
centralizer is the norm-one torus times the other $\mathrm{SL}_2$.
The homomorphism `toSecond` sends $(g,h)$ to $(1,h)$ in this model.
Its value at the ambient unipotent factor `u` is `modelShear`, by the
coordinate formulas for product sections over any commutative ring.

Over any field of characteristic zero, assume `JordanStatement`. In every
finite matrix representation of the model the value at `modelShear` minus
the identity is nilpotent. Indeed, restricting the representation along
`toSecond` gives the matrix of `u`. The model point is nonidentity since
its image under `modelι` is `u`.

Over $\mathbb Q$, assume also `CentralizerStatement`. Restricting along
the inverse of `ConnectedCentralizer.descendantIso` gives the same
nilpotence test for `descendantShear` in the connected centralizer itself.
Its image under the descendant inclusion is `u`, again proving that the
section is nonidentity.
