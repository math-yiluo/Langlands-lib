# The discrete series character on a compact Cartan

`discreteSeriesCompactCartanCharacter` proves
`DiscreteSeriesCompactCartanCharacterStatement`. For an inner-type group
with connected norm-one group, the character function representing the
trace can be chosen to satisfy Harish-Chandra's formula on the regular
compact Cartan. The parameter also gives the infinitesimal character of
the restricted Harish-Chandra module.

The proof first supplies the inputs to
`semisimpleDiscreteSeriesParametrizationReduction` on each derived group.
`integralBlattnerConstructionReduction` combines the compact Cartan
fundamental series with the unitary coinvariant bound and translation
of Jacquet weights. The remaining inputs are the integral cover, descent
of Blattner models, the square-integrability criterion, the Cartan trace
and orbit theorems, cuspidality of discrete coefficients, the regular
moment obtained from `cuspidalIdentityLimit`, and discrete elliptic
orthogonality. `discreteSeriesRegularCharacter` supplies regularity for
every choice of Borel structure on the norm-one group of the derived group.

`discreteSeriesParametrizationReduction` transfers this parametrization
to the connected norm-one group using the compact central product and
the compact Cartan exponential theorems. Finally,
`discreteSeriesCompactCartanCharacterReduction` restricts the given
representation to that group and takes the character and parameter
together from the parametrization. The identification of the iterated
norm-one group with the norm-one group transports the Haar measure and
the character function. Trace transfer then gives the required integral
identity for the original representation.

For the semisimple formula see Harish-Chandra, *Discrete Series for
Semisimple Lie Groups II. Explicit Determination of the Characters*
(1966), §41, Theorem 16, printed p. 96, with acceptability as in §39,
printed p. 90. Knapp, *Representation Theory of Semisimple Groups*
(1986), Theorem 12.7(a)–(b), printed p. 436, gives the formula and
infinitesimal character when the half sum of positive roots is
analytically integral. For the central torus decomposition see Borel
and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups* (2000), proof of II.5.4, printed
p. 41.
