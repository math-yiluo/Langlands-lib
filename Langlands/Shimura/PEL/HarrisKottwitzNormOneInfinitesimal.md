# Norm-one restriction of the Harris infinitesimal character

Kottwitz describes the archimedean packet by the infinitesimal character of the
dual coefficient representation. See Robert E. Kottwitz, *On the
\(\lambda\)-adic representations associated to some simple Shimura varieties*,
Inventiones Mathematicae **108** (1992), §3, printed pp. 657–659. The comparison
here is derived from the Lie algebra splitting in the Harris signature charts.
It applies to actions on arbitrary complex modules.

`HarrisNormOneInfinitesimalCharacterStatement` says that two actions of the
complexified similitude Lie algebra have a common infinitesimal character
exactly when their norm-one restrictions have a common infinitesimal character
and the split-centre generator acts on both by the same scalar. A common
infinitesimal character means that every element of the centre of the
universal enveloping algebra acts by the same scalar on both modules.

The signature chart transports the inclusion and projection of the product of
matrix Lie algebras. The difference between an element and its projected
component is a multiple of the central generator, with coefficient half its
similitude-factor coordinate. In the forward implication,
`LieEnvelopingEquiv.centerMapOfComplement` sends a norm-one central element into
the centre of the full enveloping algebra. The full centre also contains the
image of the split generator.

For the converse, `EnvelopingCharacterShift.shift` adds the split coordinate
times the common scalar to each enveloping generator. Composing with the
enveloping projection gives a surjective algebra map that sends central
elements to central elements. If the split generator acts by the chosen
scalar, the full action factors through this map. The proof of factorization
checks the images of the enveloping generators.

`hasDualInfinitesimalCharacter_iff_normOne` specializes the calculation to
`HasDualInfinitesimalCharacter`. The map `coefficientDualLie` acts on the
complex coefficient dual by negative transpose.
