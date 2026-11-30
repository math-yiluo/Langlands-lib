# Uniform square integrability from Fréchet-valued Eisenstein continuation

`NormOneTruncationStandardEisensteinFamilyL2OfContinuationStatement`
gives the joint measurability and locally uniform square integrability
of a standard holomorphic Eisenstein family after norm-one truncation.
It assumes `EisensteinMeromorphicContinuationStatement` and uses the
same supplied maximal compact subgroup in the standard Eisenstein
series and in truncation. The subgroup satisfies the Iwasawa conditions
for the minimal parabolic and the given standard parabolic. For each
sufficiently regular truncation parameter `T`, the conclusion gives
joint almost everywhere strong measurability on the product of the
restricted parameter measure and the quotient of the supplied Haar
measure on `G(𝔸)¹`. The squared `L²` norms have a common bound over the
compact parameter set, with the bound allowed to depend on `T`.

Apart from the continuation premise, the hypotheses are those of
`NormOneTruncationStandardEisensteinFamilyL2Statement` in the module
`AdelicStandardEisensteinTruncationL2`. The family is given by finitely
many square-integrable inducing forms `v_l` on the standard parabolic,
entire scalar coefficients `b_l`, a function `E` and a set `DE` of
parameters. For every adelic point `g`, the scalar function
`λ ↦ E(λ)(g)` is meromorphic on the whole parameter space in complex
linear coordinates with holomorphy domain `DE`
(`IsMeromorphicInCoordinatesOn`), so `DE` is open, dense and common to
all `g`. For some `R` and all `R`-regular parameters in the standard
chamber, `E(λ) = ∑_l b_l(λ) E_P(v_l, λ)`. The compact parameter set `C`
consists of real coordinates `x` with `i e(x) ∈ DE`.

The Fréchet continuation premise comes from Bernstein–Lapid (2024),
Theorem 2.3(1) and the Corollary in §8.6, p. 226. Lapid (2011), §2,
p. 312, states the Working hypothesis for controlling holomorphic
Eisenstein families in weighted derivative norms. Arthur (2005), §13,
Proposition 13.2(b), pp. 70–71, uses one common finite level and uniform
weighted derivatives in his estimate for families on the norm-one
quotient. The reduction applies that estimate at a fixed truncation
parameter to obtain the two uniform-family conclusions.

The proof uses a positive-size closed matrix realization preserving
inducing automorphy and the norm-one Lie atlas from connected
reductivity. `exists_compactGrowthLift_standardEisensteinFamily` makes
the family a compact image in one ambient uniform-growth space.
`compactGrowthFamilyNormOne` restricts it to a common compact open
finite level on the norm-one group and bounds every invariant
differential word with a common exponent. The continuous lift and
joint continuity of evaluation give a Borel family on the product
of the compact parameter subtype and the norm-one group. Its rational
invariance follows from the fixed-level smoothness predicate.
`aestronglyMeasurable_normOneTruncation_on_compact` descends the truncations
to the rational quotient and gives the asserted joint measurability.

The threshold is the larger of those for Arthur's family estimate and
locally bounded invariant inputs. The former applies to the supplied
Iwasawa compact subgroup by `exists_isNormOneFamilyEstimate`. The
latter is the first conclusion of `truncationSelfAdjoint`.
`normOneTruncationFamilyUniformL2Bound` applies the estimate with a
one-point parameter measure for each member of the lifted family.
Its common bound on a covering Siegel set and finite volume of the
norm-one quotient give the result for the exact prescribed quotient
measure.
