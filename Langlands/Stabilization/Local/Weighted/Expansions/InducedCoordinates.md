# From induction coordinates to a permuted decomposition

In Mœglin–Waldspurger, vol. 1, III.2.4, pp. 330–332, the coordinate
maps on induced functions in (4), (6) and (7) give decompositions used
to compute traces. `InducedCoordinatesStatement` constructs the relevant
`TwistBlocks` from such maps.

`Coordinates` consists of an equivariant linear equivalence $E$ to the
product of finitely many admissible representations and a permutation
$s$ of the indices. For the invertible operator $U$ on the original
space the required condition is
$$
(Ev)_j=0\quad\Longrightarrow\quad (E(Uv))_{s(j)}=0.
$$
This is sufficient to transport a vector supported at $j$ to one
supported at $s(j)$. The resulting decomposition has the given
permutation up to the displayed index equivalence. If a coordinate
realizes a model, meaning that a representation equivalence transports
the operator in that coordinate to the model operator, the diagonal
block is identified with the same model.

In the repeated case following (4), suppose $E$ intertwines the
restriction of the ambient action with the product of copies of $X$,
and transports the ambient base point operator $\pi(t)T$ to the
coordinatewise operator of $X$. The conclusion is `Copies` with
multiplicity equal to the cardinality of the index set. This is the
operator input to (3). The normalized changes of model yielding these
coordinate identities are hypotheses. No measure enters this construction.
