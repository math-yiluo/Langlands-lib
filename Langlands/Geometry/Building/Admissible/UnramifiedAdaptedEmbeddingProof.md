# Admissible embeddings through enlarged adapted pairs over the maximal unramified field

`Langlands.Geometry.Building.unramifiedAdaptedEmbedding` proves
`Langlands.Geometry.Building.UnramifiedAdaptedEmbeddingStatement`. It works
with the supplied integer-valued building data. The normalized valuation on
the maximal unramified field provides an order-one unit, which gives common
apartments in the source and realizes the integral cocharacter translations
used for uniqueness.

The enlarged translation map from the real cocharacter space of the maximal
split torus is bijective. Its reduced component is the quotient by the root
annihilator. This annihilator is the image of the real cocharacters of the
split component, on which the central component is the restriction-evaluation
isomorphism to the real dual of the rational characters. Any two source points
admit coordinates in one enlarged chart. If their images under an admissible
map agree, injectivity of the target chart and of the cocharacter map induced
by the closed immersion forces their displacement to be zero. Equivariance
and the chart translation law give the normalizer and stabilizer conditions at
every graph point. The split component factors through the maximal split
torus, so the image point also belongs to the required torus locus.

For existence through an adapted pair, choose source and target charts through
the two points as in the adapted-chart condition. The apartment map sends the
source point to the target point and takes a displacement to the translation
given by the torus map. Extend it to translates by equivariance. For two
presentations of the same source point, the reduced apartment quotient gives a
normalizer element matching their reduced coordinates. The accompanying sharp
fixer has zero rational character valuation, so the normalizer also matches
their central coordinates. The relative group element then differs from the
conjugated normalizer by a point stabilizer. The adapted normalizer equivariance
and stabilizer inclusion give equality of the two proposed target values.
Translating the charts transports the torus-map identity and gives the
admissibility conditions for the resulting function.

For uniqueness, fix a source chart through the point where two admissible
maps agree. A cocharacter evaluated at an order-one unit acts by its negative
on the enlarged apartment. The reduced part of this formula comes from the
centralizer translation and the central part from the order of the character
evaluation. Equivariance therefore gives agreement at every integral
cocharacter displacement. The agreement set in the real cocharacter space is
convex. Both chart maps preserve affine interpolation, and matching endpoints
in the target give matching segments by the reduced quotient segment lemma and
the central translation action. Integer cocharacters have full convex hull
in their realification. The proof interpolates between consecutive integer
multiples of a cocharacter and uses tensor induction for finite sums.
Agreement on the source chart now extends to the entire building by
equivariance.

## Sources

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Lemma 14.2.1 gives injectivity (printed p. 495, PDF p. 526).
Definition 14.5.1 and Remark 14.5.2 give the adaptedness conditions
(printed p. 500, PDF p. 531). The correspondence is Proposition 14.6.1
and Proposition 14.6.2(2) (printed pp. 502–504, PDF pp. 533–535).
The quotient construction above uses enlarged apartments directly.
The corrections of 1 November 2024, `kaletha-prasad-2024-corrections`,
SHA-256 `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
leave the Chapter 14 results unchanged.
