# A local commutative model for a diagonal centralizer

`HasCommutativeModel` asks for a `CentralizerModelOn` whose underlying
group object is commutative. Thus the group scheme is affine, connected
reductive and equipped with identifications on every affine test,
natural under change of coefficients.

For the centralizer algebra of a rational similitude,
`hasCommutativeModel_of_torus` starts with the assumption that the unitary
scheme of this algebra becomes a torus over the local field. The torus
properties supply affineness, connected reductivity and commutativity.
`unitaryCentralizerTestEquiv` and its naturality theorem give the points
of the diagonal centralizer in the required coordinates.

`hasCommutativeModel_diagonal` applies this construction in a unitary
division datum. It assumes that the centralizer algebra is commutative
and the given local unitary point has underlying unit the scalar extension
of the rational unit. Choose a rational basis of the centralizer algebra.
`chartCentralizerGroup_isTorus` proves the torus hypothesis and
`unitaryCentralizerOn_eq_diagonal` identifies the two subgroup families
on all test algebras. This supplies the model for the given unitary point.
