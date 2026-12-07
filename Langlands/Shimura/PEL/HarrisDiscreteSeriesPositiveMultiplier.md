# Harris packet members when the multiplier is positive

`HarrisDiscreteSeriesExistenceStatement` (module
`Langlands.Shimura.PEL.HarrisDiscreteSeriesPacketReduction`) asks for an essentially
discrete-series representation of the real Harris similitude group `G` with central
character `χ⁻¹` and the infinitesimal character of the dual of an irreducible coefficient
system `ρ`. This is an instance of Harish-Chandra's existence theorem for discrete series
(Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
Theorem 16). This module proves the statement by an explicit construction whenever every
element of the norm-one group `G₁ = normOne σ` has positive multiplier. By
`harrisMultiplier_pos` (module `Langlands.Shimura.PEL.HarrisKottwitzNormOneChart`) this
holds when the rank `n` is at least `3` or there is a real place other than
`C.distinguished`. The theorem `exists_isPacketMember_of_rank` covers that case.
`harrisDiscreteSeriesExistence_of_singlePlace` then derives the full statement from its
case of rank two with a single real place, stated as
`HarrisSinglePlaceDiscreteSeriesExistenceStatement`. This module does not prove that
remaining case.

The construction is the classical one by holomorphic discrete series. At the distinguished
place the group is `U(n - 1, 1)`. The ball model of its holomorphic discrete series is
tensored with irreducible finite-dimensional representations of the compact unitary groups
at the other places. The result is transported to `G₁` along the positive-multiplier chart
and extended to `G` by the central character. The weights are read off from the highest
weights of the coefficient system and of its dual. The infinitesimal characters are
compared one matrix place at a time.

## General lemmas

- `lift_comp_lieEnvelopingMap f g`: extending the composite of Lie homomorphisms `f ∘ g`
  to the enveloping algebra is the extension of `f` composed with the induced map
  `LieEnvelopingEquiv.map g`. Both are algebra maps that agree on the generators.
- `harrisUnitaryLiePlaceReindex_harrisMatrixPlaceLie e i Y`: reindexing the places by
  `e : I ≃ J` sends the matrix `Y` at the place `i` to `Y` at the place `e i`. The proof
  compares coordinates of `Pi.single`.

## Placewise central scalars

Section variables: an equivalence `e : (E →+* ℝ) ≃ J`, positivity `hpos` of the multiplier
on `G₁`, a representation `π` of `U = HarrisUnitaryGroup n J (e d)` on a Hilbert space and a
Lie action `δ` on its `K`-finite vectors.

`exists_lift_harrisNormOnePlace_eq_smul`: assume that `π` is continuous, topologically
irreducible and admissible, that `δ` makes the `K`-finite vectors a `(𝔤, K)`-module, that
`δ` differentiates `π` along unitary tangent curves, and that the norm-one centre acts
through the reindexed chart `harrisReindexedNormOneChart D C e hpos` by `χ⁻¹`. Then for every
real place `i` and every central element `z` of `U(𝔤𝔩_n(ℂ))`, the matrix factor at `i`
(`harrisMatrixPlaceLie n I i`, composed with `δ` after reindexing) sends `z` to a scalar.

Proof. `harrisNormOneRealRepresentation` (module
`Langlands.Shimura.PEL.HarrisKottwitzNormOneRepresentation`) builds from these data a
`RealRepresentation` `P`. Its central character is `χ⁻¹` by
`hasCentralCharacter_transportNormOneAction_iff`. By `harrisFinitePartInfinitesimalCharacter`
(module `Langlands.Shimura.PEL.HarrisFinitePartInfinitesimalCharacterProof`), the central
element `harrisLowerPlaceCenter D C i z` acts on `P`'s finite vectors by a scalar `c`.
Conjugation by `transportNormOneFiniteEquiv` identifies `P`'s Lie action, restricted along
`normOneLieInclusion`, with the reindexed `δ`. The extension `extendNormOneLieAction` adds a
multiple of the identity proportional to the split coordinate, and this coordinate vanishes
on the image of the inclusion. Since conjugation fixes scalars, `z` acts at `i` by the same
`c`. `lift_comp_lieEnvelopingMap` moves between the two enveloping-algebra extensions.

## Weight sums

- `sum_hwWeight_eq_hwPlaceDegree e i`: the coordinates `hwWeight e i c` of the highest weight
  of `hwPoly e` at the place `i` add up to `hwPlaceDegree e i`. Both sides count the
  exponent `e i m` once for each `c ≤ m`, which is `m + 1` times.
- `hwTwistPlaceDegree_weightExponents wt hwt i`: for a decreasing integral weight `wt`, the
  exponent `hwTwistPlaceDegree (weightExponents wt) (weightShift wt) i` by which a scalar at
  `i` acts in the determinant-twisted model is `∑ p, wt i p`. This follows from the previous
  lemma and `hwWeight_weightExponents` (module
  `Langlands.Representation.GLHighestWeight.DeterminantTwist`).

## Dual coefficient weights

`sum_harrisCoefficientDualWeight_eq_neg`: let `μ` be an integral highest weight of the
complexified coefficient representation `harrisCoefficientMatrixLie D C ρ`, with highest
vector `v`, and let `wtD` be an integral highest weight of the dual representation, with
highest functional `f`. Then at every place `i`, `∑ p, wtD i p = -∑ p, μ i p`.

Proof. Let `1ᵢ` be the identity matrix at `i` and zero elsewhere. It is diagonal and
central in the product of matrix Lie algebras. Hence it acts on `v` by `∑ p, μ i p`, and the
corresponding eigenspace is stable under the whole Lie algebra. The coefficient
representation is irreducible (`isIrreducible_harrisCoefficientMatrixLie`), so `1ᵢ` acts by
this scalar everywhere. The dual action is the negative transpose
(`harrisCoefficientDualMatrixLie_eq_neg_dual`), so `1ᵢ` acts on `f` by `-∑ p, μ i p`. It also
acts by `∑ p, wtD i p`, and `f ≠ 0`.

## The compact-place tensor product

Section variables: rank `m + 2`, a finite type `J` with `eI : (E →+* ℝ) ≃ J`, an antitone
ball weight `wtB`, exponents `ew` and shifts `cw` at the places of
`I₀ = {j // j ≠ eI d}`. `T = harrisCompactTensorDiscreteSeries wtB hwtB ew cw` is the ball
discrete series at `eI d` tensored with the determinant-twisted unitarized
highest-weight representations at the places of `I₀`. Its Lie action on `K`-finite
vectors is `δT = harrisCompactTensorLie wtB hwtB ew cw` (module
`Langlands.Shimura.Unitary.HarrisCompactTensorDiscreteSeries`).

- `hasCommonInfinitesimalCharacter_harrisCompactTensor`: assume that `wtB = j ↦ -μ d j.rev`,
  that `hwWeight ew j p + cw j = wtD (eI.symm j) p` at the places of `I₀`, and that every
  central element acts at every place on `δT` (after reindexing) by a scalar. Then the dual
  coefficient Lie action, restricted to the norm-one Lie algebra, and the reindexed `δT`
  have a common infinitesimal character. By
  `hasCommonInfinitesimalCharacter_iff_harrisMatrixPlace` (module
  `Langlands.Shimura.PEL.HarrisKottwitzMatrixInfinitesimalCharacter`) it suffices to compare
  the scalars at each place `i`. At `i = d`, `harrisCompactTensorLie_place_distinguished`
  (module `Langlands.Shimura.PEL.HarrisCompactTensorPlaceCharacter`) gives the character of
  `harrisBallRightWeight wtB` at the transposed element. By `character_harrisBallRightWeight`
  this is the character of `-μ d` at the transposed element, which is the dual coefficient's
  scalar by `lift_harrisCoefficientDualPlaceLie_eq_rightCharacter` (module
  `Langlands.Shimura.PEL.HarrisCoefficientPlaceCharacter`). At `i ≠ d`,
  `harrisCompactTensorLie_place_character` gives the lower Verma character of
  `p ↦ hwWeight ew (eI i) p.rev + cw (eI i)`. By hypothesis this is `p ↦ wtD i p.rev`, the
  dual coefficient's character by `lift_harrisCoefficientDualPlaceLie_eq_character`.
- `harrisCompactTensor_centralCharacter`: assume `hr`, `hpos`, that `χ` is the central
  character of the coefficient representation, that `hwTwistPlaceDegree ew cw j` is the sum
  of the coordinates of `wtD` at `eI.symm j` for `j ∈ I₀`, and that `∑ j, wtB j` is the sum
  at `d`. Then every point of the norm-one centre acts on `T`, through the reindexed chart,
  by `χ⁻¹`. By `harrisNormOneRestrictedCentralCharacter_iff_harrisScalarPower` (module
  `Langlands.Shimura.PEL.HarrisKottwitzMatrixCoefficientCharacter`) it suffices to check the
  points `harrisSignatureCircleScalar` with circle coordinates `t`. These act on `T` by
  `∏ⱼ tⱼ^(exponent at j)` (`harrisCompactTensorDiscreteSeries_scalar`). The required
  character `harrisScalarPowerCharacter` is `∏ᵢ tᵢ^(∑ p, wtD i p)`. The two products agree
  after reindexing by `eI` and splitting off the place `eI d`. The chart
  `harrisNormOneChart` and the matrix chart `harrisNormOneMatrixChart` agree on these
  points, by injectivity of the unitary inclusion.

## The positive-multiplier packet member

`exists_isPacketMember_of_equiv D C ρ eI hr hρ χ hχ μ`: in rank `m + 2`, under `hr`, for
an irreducible coefficient `ρ` with central character `χ` and a Haar measure `μ` on `G₁`,
some `RealRepresentation` on a carrier in the lowest universe is a packet member.

Construction. The multiplier is positive on `G₁` by `harrisMultiplier_pos`.
`exists_harrisCoefficientIntegralHighestWeight` and
`exists_harrisCoefficientDualIntegralHighestWeight` give antitone integral highest weights
`μw` of the coefficient system and `wtD` of its dual. The ball weight is
`wtB j = -μw d j.rev`, which is antitone. At each place `j ∈ I₀` the compact factor uses
`weightExponents` and `weightShift` of `j ↦ wtD (eI.symm j)`. Its highest weight is then
`wtD` at that place by `hwWeight_weightExponents`, and its scalar exponent is the weight sum
by `hwTwistPlaceDegree_weightExponents`. At `d`, `∑ j, wtB j = ∑ p, wtD d p` follows from
`sum_harrisCoefficientDualWeight_eq_neg` and reindexing by `Fin.revPerm`.

The representation `T` is continuous, topologically irreducible and admissible, its
`K`-finite vectors form a `(𝔤, K)`-module, `δT` differentiates it, it is unitary, and all its
coefficients are square-integrable. These are the corresponding results of
`Langlands.Shimura.Unitary.HarrisCompactTensorDiscreteSeries`. Square-integrability is
used with the Borel structure on the unitary group. This group is second countable as a
subspace of the units of a finite product of matrix algebras, and these units embed in the
product of that algebra with its opposite (`Units.isEmbedding_embedProduct`). So multiplication and inversion are measurable. The central
character is `harrisCompactTensor_centralCharacter`. The placewise scalars are
`exists_lift_harrisNormOnePlace_eq_smul`, and with them the infinitesimal character is
`hasCommonInfinitesimalCharacter_harrisCompactTensor`.
`harrisNormOnePacketRepresentation` (module
`Langlands.Shimura.PEL.HarrisKottwitzNormOnePacketConstruction`) turns these data into a
packet member.

## General rank and the remaining case

- `exists_isPacketMember_of_rank D C ρ hr hρ χ hχ μ`: in any rank `n`, under
  `hr : 3 ≤ n ∨ ∃ i, i ≠ C.distinguished`, there is a packet member in every carrier
  universe. Write `n = m + 2`, which is possible since `1 < n` (`C.rank_gt_one`). Apply the
  previous theorem with `Fintype.equivFin (E →+* ℝ)`. Then move the result to the requested
  universe by `RealRepresentation.exists_isPacketMember_ulift` (module
  `Langlands.Shimura.PEL.HarrisKottwitzHilbertTransport`).
- `HarrisSinglePlaceDiscreteSeriesExistenceStatement D C ρ`: the proposition that
  `n = 2` and `∀ i, i = C.distinguished` imply `HarrisDiscreteSeriesExistenceStatement D C ρ`.
  This is the only case in which `G₁` can contain an element of multiplier `-1`
  (`rankTwo_singlePlace_of_multiplier_neg`, module
  `Langlands.Shimura.PEL.HarrisKottwitzRankTwoExchange`).
- `harrisDiscreteSeriesExistence_of_singlePlace`: this proposition implies
  `HarrisDiscreteSeriesExistenceStatement D C ρ`. If `hr` holds, use
  `exists_isPacketMember_of_rank`. Otherwise `n ≤ 2`, so `n = 2` since `1 < n`, and every
  real place is `C.distinguished`.
