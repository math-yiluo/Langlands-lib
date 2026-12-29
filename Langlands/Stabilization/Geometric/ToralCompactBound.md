# A compact bound for semisimple elements in a commutative subgroup

To use the regular orbital integrals of Arthur, *A stable trace
formula III*, §3, pp. 39–41, with support compact modulo a central
torus, one needs to control central translations. The internal
estimate here applies to any topological group with a matrix
representation which is a closed embedding over a proper nontrivially
normed field of characteristic zero.

Suppose the matrices of a commutative subgroup are geometrically
semisimple. `compact_classes` bounds the subgroup elements conjugate
to members of a fixed compact set by a compact subset of the ambient
group.

The linear span of a commuting family of semisimple matrices still
consists of semisimple matrices. This follows by induction on the
span, using commutation after scalar extension at the addition step.
On this space the vector `lower` of coefficients below the leading
term of the characteristic polynomial vanishes only at zero. Indeed,
its vanishing gives nilpotence by Cayley–Hamilton. The coefficients
are continuous and each is homogeneous of positive degree. Thus
`CartanProper.isCompact_preimage` applies on the span. Taking the
preimage of the coefficient image of a compact set gives the matrix
bound `compact_matrices`.

Conjugacy preserves these coefficients. Apply the bound to the
matrices of the given compact set and its inverse together. The
matrix and inverse matrix of each subgroup element in question lie
in the resulting compact set. The closed embedding into the product
of the matrix space and its opposite now gives the assertion.
