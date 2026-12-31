# Induction from the full group at parameter zero

`Generation.identityInduction` proves `Generation.IdentityInduction` in
`InductionGenerationInputs`. For an admissible source character and an
irreducible tempered twisted pair on the source, it constructs a chart and a
series whose trace at zero is the given twisted trace. This is the full-group
case needed when the inducing pair already lives on the ambient group.

## The measured chart

Take both the parabolic and the Levi to be the full group, with the identity
inclusions and translation element one. The identity parabolic results in
`GroupScheme.Rational.IdentityParabolic` identify the unipotent radical with
the trivial group scheme and give the product decomposition. On rational
points the radical and the auxiliary compact subgroup are both trivial. Each
has the Dirac measure at one. The modulus square root is constant one, and
pushing the product of the given Haar measure and the two point masses along
the chart just projects to the first coordinate. Hence the given measure and
character satisfy `SourceRestriction` for this chart, denoted by
`Generation.FullGroup.levi`.

## Evaluation of sections

Choose lattice coordinates by `hasLatticeCoordinates` and use
`twistedInduction` to obtain a common model and induced action. At parameter
zero the phase and modulus factor are one. Section covariance therefore gives
$f(g)=\pi(g)f(1)$. Evaluation at one is a linear equivalence whose inverse
sends a vector to its orbit map. This map is locally constant by smoothness.
The equivalence `Generation.FullGroup.evaluation` works for any choice of
lattice coordinates. Under `SameRestriction`, transport to any parameter
preserves the value at one since one belongs to the compact subgroup.

Compose the model identification at zero with evaluation. The translation
law in `Induces` makes this a representation equivalence. Applying the
origin law in `Induces` with all group arguments equal to one identifies the
conjugated origin operator with the given twisting operator, since the height
of one is zero. `BaseChange.twistedDistribution_eq_of_equivalent` now gives
the trace equality. Irreducibility supplies the remaining field of `Series`.
