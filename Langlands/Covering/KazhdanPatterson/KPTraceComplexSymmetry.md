# Conjugate transpose on complex covering groups

At a complex infinite place, `ComplexPlace.splitAdjoint` lifts the conjugate
transpose on the matrix model of the general linear group while keeping the
coefficient in `ComplexPlace.splitEquiv` fixed. This internal construction is
adapted to the criterion `HasSphericalSymmetry` for the radial covering tests.

Write $P$ for `project` and $j$ for the homomorphic section corresponding to
coefficient one. The lift at $x$ is
$$ x j(Px)^{-1}j((Px)^*). $$
The section is continuous by `continuous_lift_of_isLocalHomeomorph`, using
openness at the identity of the power map and the exponent of the central
kernel. This gives `continuous_splitAdjoint`. The two split coordinates detect
equality, so the formula defines an anti-involution by commutativity of the
coefficient group and the adjoint identities.

`coverTest_symmetry` applies to any bi-unitary function on the linear model.
`Group.InternalPolarFactors.exists_unitary_posDef_factors` applied to the whole
group writes $g=kb$ with $k$ unitary and $b$ positive definite. Hence
$g^*=k^*gk^*$. Both translating factors lift by $j$ and have trivial phase, so
the lifted adjoint fixes the covering test and the two translations required
by the symmetry criterion preserve it. `coverPower_symmetry` applies this to
all convolution powers of `radialTarget`, using `BiUnitary.powers` and the
scalar in `coverPower`.

The module also proves that `HasSphericalSymmetry` is preserved by scalar
multiplication and by taking a finite product of functions on separate group
factors. The anti-involution acts on each coordinate independently.
