# Reduction of the common-Levi weak-packet estimate

`commonLeviWeakPacketDecayStatement_of_inputs` proves `CommonLeviWeakPacketDecayStatement`
from `CommonLeviWeakTermExpansionStatement` and `LeviDiscreteSeriesWavePacketDecayStatement`
in [`RationalSemistandardWavePacketWeakPacketDecayInputs`](RationalSemistandardWavePacketWeakPacketDecayInputs.md).
This is the passage from the pointwise expansion to the packet estimate on p. 304 of
Waldspurger's paper, for equal inducing and target Levis.

The normalized orbit measure is the pushforward of the unitary character measure under
`discreteSeriesOrbitMap`, scaled by the reciprocal of the finite stabilizer cardinality.
The density and the weak terms are continuous on the orbit, so `integral_smul_measure` and
`integral_map` convert the orbit integral to a scaled integral over the character torus.
The pointwise expansion replaces its integrand by a finite sum. Each summand is continuous
on the compact source torus because its scalar factor is smooth in circle coordinates and
character evaluation at a fixed group element is continuous. The finite sum can therefore
be integrated term by term.

For each summand, a second application of `integral_map` integrates the discrete-series
coefficient against the pushforward of the character measure by `θₖ`. The pushforward is
finite and left invariant by continuity and surjectivity of `θₖ`. The Levi packet hypothesis
then bounds the norm of this integral by a constant times `Ξ^M(x) (1 + σ(x))⁻ʳ`. The sum
of the constants, multiplied by the stabilizer factor, gives the constant of the target
inequality by the triangle inequality.
