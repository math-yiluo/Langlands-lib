# Real representations from the Harris norm-one chart

Suppose that the norm-one group has positive multiplier and that an action
in the reindexed unitary chart is continuous, irreducible, and admissible.
Given its finite-vector Lie action and a differentiable positive scalar
character obtained by restricting a continuous character of the real
centre, `harrisNormOneRealRepresentation` constructs a `RealRepresentation`.
The hypotheses include compatibility of the unitary finite-vector actions
and their differentiation along unitary tangent curves.

The compact transport identifies the two finite-vector submodules inside
the common Hilbert space. `transportNormOneFiniteEquiv` is the linear
equivalence given by this equality. `transportNormOneLieAction` carries the
unitary Lie action through that equivalence and adds the scalar action of
the split Lie direction. Its value in the Hilbert space is given by
`coe_transportNormOneLieAction`.

The Harish-Chandra module axioms pass through the reindexing of the
stabilizer pair and the split scalar extension. The proof uses the
finite-vector equivalence to pull back the linear functionals in the
continuity and differentiation axioms. The derivative along the real
similitude exponential follows from the unitary exponential comparison
and the derivative of the positive scalar character.
