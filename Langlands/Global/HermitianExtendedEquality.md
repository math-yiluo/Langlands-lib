# Equality of weights from the extended Hermitian phase measure

Let the diagonal block be nonempty with symmetric unit coefficients over
a finite dimensional rational division algebra with involution of the
second kind. Suppose that the punctured theta measure is finite on compact
sets and that a second measure represents the phase series with its ambient
mass on all Wigner tests. Assume `HasPlaneBoxMeasures` for both, using the
same real chart measures and finite level measures $\nu_i$ concentrated
on their respective levels. Use nonnegative weights $m_i$ for the theta
measure and one nonnegative constant weight $a$ for the phase measure.

`IsPlanePhaseMeasure.mass_eq` gives $m_i=a$ whenever $\nu_i$ is nonzero
and finite on compact sets. The hypotheses include the two box identities
and their temperate growth conditions. The result does not construct the
orbital measures or prove these identities.

## Rational transformations

`planeRationalCharacter` uses the symmetric trace representative
`rationalModulationParameter` to turn a rational functional into a
character of the level quotient. The trace coordinate identity
`traceLevelTuple_dot` and scalar extension of the representative show
that its pullback is the split quadratic character. It equals one at the
zero class. Thus `IsPlanePhaseMeasure.multiplier` gives invariance of
the discrepancy under rational modulation. Together with its Fourier
and Levi identities this covers all the generators in `frameLeviGenerators`.

## Reduction to a box

Choose a support point of $\nu_i$ and a compact open subgroup containing
it. Its finite mass and the support point allow the use of
`mass_eq_of_planeReduction`. The initial tests are real Schwartz functions
cut off on that subgroup. They are Schwartz–Bruhat in row coordinates,
so they are Wigner tests. Apply `exists_planeWignerCover` and equip the
permutation group with `blockTopology` for the resulting bounded block.
This makes the block compact. `HasFramePhaseBounds.plane_local_bound`
provides the majorants. `adelicPlaneModulation_box` identifies the real
action on the initial tests, and positive dilations have scalar factor one
in the required transformation law. The generator invariance above supplies
the final hypothesis of the reduction.
