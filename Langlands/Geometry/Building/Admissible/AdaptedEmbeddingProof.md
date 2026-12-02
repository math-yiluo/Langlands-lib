# The admissible embedding through an adapted pair

`Langlands.Geometry.Building.adaptedEmbedding` proves
`Langlands.Geometry.Building.AdaptedEmbeddingStatement`. It constructs the map
through the prescribed pair in the enlarged buildings, proves uniqueness and
the translation formula in every permitted target chart, and verifies the
reduced apartment assertion for every factorization in the statement.

## Descent on the enlarged building

`ValuationBuildingData.enlargedTranslation_bijective` identifies the full real
cocharacter space with the translation space of the enlarged apartment. The
kernel of the projection to the reduced translation space is the real
cocharacter space of the split component. Evaluation on the restrictions of
rational characters identifies that kernel with the central factor, since
character restriction is injective with finite-index image. Thus a lift of a
reduced translation can be corrected by a unique vector in the kernel to
realize any specified central translation.

Fix charts through the adapted pair. Every source point is a group translate
of a point in the chosen enlarged apartment, and every point of that apartment
is a cocharacter translate of its base point. Send such a presentation
`k · (x̃ + v)` to `e(k) · (ỹ + v)`. An equality of presentations gives a
normalizer element matching the reduced coordinates by
`ApartmentQuotient.mk_eq_mk_iff`. It matches the central coordinates too, since
the associated sharp fixer acts trivially on the central factor. After
removing the conjugate of this normalizer element, the group element relating
the presentations fixes the enlarged source point. The normalizer
equivariance and the stabilizer inclusion in `IsAdaptedChart` give equality of
the images. This applies the quotient argument of KP Proposition 14.6.1
directly to the enlarged building using the conditions of Definition 14.5.1
and Remark 14.5.2. The descended formula is equivariant, and conjugation
transports the chart torus square to every translated source chart, proving
admissibility.

## Agreement of chart translations and uniqueness

For two target charts through the same point with the same embedded source
torus, evaluate an integral cocharacter of that torus at a uniformizer. It acts
by the negative of the cocharacter vector in each chart. The proof uses the
centralizer translation in the reduced coordinate and rational character
valuation in the central coordinate. The chart torus squares give the same
rational point of the target group, so the two chart translations agree for
all lattice vectors.

The set of real vectors on which the two translations agree is convex.
`ApartmentQuotientSegment` identifies the closed segments between equal
reduced chart images, and the central translations preserve affine
combinations. Integer floor interpolation gives agreement for all real
multiples of a lattice vector. Induction on the tensor product gives agreement
for sums by writing `r · (v + w)` as the midpoint of `(2r) · v` and
`(2r) · w`. This proves the chart comparison used in the enlarged assertion,
corresponding to overlap agreement in KP Proposition 9.7.2(1). The apartment
clause of any admissible map supplies the translation formula in one chart,
and the comparison gives it in every permitted chart. The formula determines
the map on a source apartment through `x̃`, and equivariance determines it on
all group translates of that apartment.

## The reduced apartment

The proof of injectivity for an enlarged admissible map along a monomorphism
uses the argument of KP Lemma 14.2.1. Put two source points in a common
enlarged apartment by lifting a common reduced apartment. The chart square
makes the chart torus map a monomorphism, so it is injective on real
cocharacters. The bijectivity of enlarged translation then lets equality of
the target chart points detect equality of the source points. Applied to the
map `ψ` in the factorization, injectivity gives `ϕ(x) = y_M` by comparing the
first coordinates of the two preimages of `ỹ`.

For the normalized restriction of `ϕ`, equivariance cancels the group
transport by `e_M(g)`. The base apartment clause and the normalizer action give
the required equivariance. To prove injectivity modulo the root annihilator,
the proof uses the Lie inclusion along the monomorphism `e_M`, conjugated
into the target chart. Each source relative root is the restriction of a
target relative root. Thus a translation that vanishes in the target reduced
translation space vanishes on all source roots and is zero in the source
reduced translation space.

## Source

Tasho Kaletha and Gopal Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Proposition 14.6.1 and its proof are on printed pp. 502–503 (PDF pp. 533–534).
The quotient is Proposition 4.4.4, printed p. 183 (PDF p. 214). The chart
comparison corresponds to the overlap assertion of Proposition 9.7.2(1),
printed p. 369 (PDF p. 400). The injectivity argument is in Lemma 14.2.1, printed p. 495
(PDF p. 526). The adapted conditions are in Definition 14.5.1 and Remark
14.5.2, printed p. 500 (PDF p. 531).
