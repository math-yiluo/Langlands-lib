# Reduction of the virtual orbit series to rational character identities

`OrbitSeriesReductionStatement` isolates the passage from single induced
representations to the virtual orbit in `OrbitSeriesStatement`. It assumes
`RationalDescentStatement` for the original parameter space and the
inducing orbit, and `RationalWeightedCharacterStatement` for the face
systems. The lattice of the inducing orbit lives in `Type 0`, which
accounts for the zero universe levels in these hypotheses. The
representation universe, the universe of the original parameter space
and the universe of the real root space remain arbitrary.

This is an internal implication between the three named statements.
Descent supplies face data and a formula for each inducing summand.
Linearity and the common phase give the virtual trace formula. The
weighted character laws on the faces supply smoothness and the height
cutoff identity. These are the inputs to Fourier inversion and the
finite projected support bound. The joint projection is injective on
each face with nonzero determinant by the relative space conditions in
`DescentGeometry`. The conclusion includes both the existence of a
descent series and the explicit identities for arbitrary face data and
probability Haar measure.
