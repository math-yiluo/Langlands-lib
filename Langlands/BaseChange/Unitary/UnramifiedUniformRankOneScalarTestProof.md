# Scalarity of normalized reflection intertwiners

Keys (1982), §2 and §3, printed pp. 398–399, identifies the scalar reflections
by evaluating the inducing character at the corresponding rank-one translation.

`unramifiedUniformRankOneScalarTest_of_groupoid` chooses a simple direction
and a Weyl element carrying both the root and the coroot to that direction.
The relative Weyl comparison preserves the root kind. Translating the
character preserves unitarity, and the conjugate reflection stabilizes the
translated character. The Iwasawa decomposition and the hyperspecial chamber
theorem allow `unramifiedUniformSelfIntertwinerExistence_of_groupoid` to
produce a uniformly normalized endomorphism for this reflection.
Conjugation in the intertwining groupoid identifies scalarity of
the original operator with scalarity of the new one.

Apply `simple_normalized_scalar_iff` to the new operator. Its single inversion
makes the reciprocal normalizing factor a rank-one expression. The two-cell
geometry and Iwasawa decomposition give the finite integral expansion on the
kernel of evaluation at one. The simple criterion follows from this expansion
and the test section on the open cell of the minimal enlargement of the Borel.
Transport of the rank-one parameter and equality of kinds give the result at
the original character.

`unramifiedUniformRankOneScalarTest` applies this reduction to
`unramifiedIntertwiningGroupoid`, which supplies the normalized operators
and their composition law.
