# Harish-Chandra modules on tensor products and their central eigenspaces

`isGKModule_tensor` equips the algebraic tensor product of two
Harish-Chandra modules for a compatible pair with the diagonal compact
action and the sum of the Lie actions on the two factors. To differentiate
a coefficient of a pure tensor, the proof expands the first compact
orbit in a finite basis and applies the scalar product rule to each term.
Uniqueness of the derivative identifies the differentiated expansion with
the first Lie action. Finite orbits and coefficient continuity come
from `CompactFiniteTensorRepresentation`.

`isAdmissibleGKModule_tensor` proves admissibility when the first factor
is admissible and the second is finite-dimensional with continuous
coefficients. The proof moves the finite-dimensional factor to the
source of each compact intertwiner by duality. The resulting source is
finite-dimensional with continuous coefficients, so admissibility of
the first factor gives finite-dimensionality of that intertwiner space.

For a real reductive group of inner type,
`generalizedEigenspaceSubrepresentation` and `generalizedEigenspaceLieAction`
restrict the two actions to the simultaneous generalized eigenspace
for a function on the enveloping center. The Lie operators commute with
central operators by centrality. The compact operators commute with
them by enveloping-algebra covariance and the inner type hypothesis.
`isGKModule_generalizedEigenspace` obtains the coefficient conditions by
extending linear functionals, and
`isAdmissibleGKModule_generalizedEigenspace` uses the inclusion into the
ambient module to inject the compact intertwiner spaces.

`isTensoringImage_generalizedEigenspace` uses the subspace inclusion as
the intertwiner into the tensor product. Its range is the full simultaneous
generalized eigenspace, the subspace used in Knapp's tensoring functor
(Knapp 1986, §X.9, Proposition 10.41 and p. 378).
