# Constructing the real orbital factors with a prescribed centralizer measure

First let a group be embedded as a closed subgroup of $R\times K$, with $R$ locally compact abelian and $K$ compact. Pulling back a compact neighborhood in $R$ times all of $K$ gives a compact neighborhood of the identity. Left and right translation by any element have identical preimages of this set, since membership depends only on the abelian coordinate. A right translate of Haar measure is a scalar multiple of Haar measure. Its mass on this neighborhood agrees with the original finite positive mass, so the scalar is one.

This applies both to a real group in a similitude chart and to all of its closed twisted centralizers. Choose Haar on each centralizer, replacing the choice at the specified point by the prescribed measure. Right invariance and `compatibleMeasureExists` provide the corresponding quotient measures.

Finally `similitudeInfiniteConjugacy` gives a simultaneous conjugator and a continuous multiplicative equivalence on centralizers. Use the prescribed measure below and its pushforward under this equivalence above. The resulting pair satisfies the hypotheses of `similitudeRealOrbitalComparison`, which supplies the averaged orbital equality.
