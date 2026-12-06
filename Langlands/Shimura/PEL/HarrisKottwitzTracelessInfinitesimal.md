# Infinitesimal characters and the traceless Harris Lie algebra

The Harris norm-one matrix Lie algebra is a product of complex matrix Lie algebras. The maps
`harrisTracelessLieInclusion` and `harrisTracelessLieProjection` split off the product of special
linear Lie algebras. At each place the projection subtracts \((\operatorname{tr}X_i/n)1\).
The complement is the sum of those multiples of the single-place identity directions
`harrisScalarLieDirection`.

The theorem `hasCommonInfinitesimalCharacter_iff_harrisTraceless` characterizes when two actions
have a common scalar on every element of the enveloping-algebra centre. That condition is
equivalent to agreement on the scalar of every single-place identity direction and a common
infinitesimal character on the traceless product.

Each identity direction commutes with the Lie generators, so its image in the enveloping algebra
is central. The inclusion of the traceless product preserves the centre by
`LieEnvelopingEquiv.centerMapOfComplement`, since its complement commutes with the entire matrix
Lie algebra. This gives both tests from a common infinitesimal character.

Conversely, write \(c_i\) for the shared scalar of the identity at \(i\). The linear functional
\[
X \longmapsto \sum_i \frac{\operatorname{tr}X_i}{n}c_i
\]
vanishes on commutators and on the traceless product. Compose the enveloping-algebra character
shift `EnvelopingCharacterShift.shift` by this functional with the map induced by the traceless
projection. The resulting algebra homomorphism sends the generator for \(X\) to the generator
for its traceless projection plus the scalar above. The inclusion supplies a right inverse, so
the homomorphism sends central elements to central elements. Both enveloping-algebra actions
factor through it by the single-place scalar identities on Lie generators. Agreement on the
traceless centre therefore gives agreement on the original centre.

This is the product-matrix form of the scalar restriction argument in
`HarrisKottwitzNormOneInfinitesimal`, using the matrix trace projection from
`SpecialLinearCasimir`.

The map `extendHarrisTracelessLieAction` constructs an action with those
scalar values from an action of the traceless product. It evaluates the
shifted generator by the lift of the traceless action. The trace term
vanishes on the traceless product, so the extension restricts to the
original traceless action. In positive dimension the projection of
each place identity is zero and its trace divided by the matrix size
is one. Thus each identity acts by its prescribed scalar, and for actions
with those scalars the extension has the common infinitesimal character
exactly when the traceless actions do.
