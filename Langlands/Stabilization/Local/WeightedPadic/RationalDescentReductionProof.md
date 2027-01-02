# Recovering the descent identity from the face weights

`rationalDescentReduction` assumes block regularity and central vanishing
for each of the two height spaces. It uses the single-Levi weighted character
theorem obtained from block regularity in `CofinalWeightedCharacterProof`.
The existence argument from `DescentFromBlocksProof` applies the parabolic
test theorem to the original test function on each face. It pairs these
normalized constant terms with weighted families, using central vanishing
to supply the zero family when the character on the innermost space is
inadmissible.

Suppose first that the innermost character is admissible. Central vanishing
propagates admissibility to the ambient spaces. Twisted induction supplies
the restriction and induction data. For any such data,
`inducedTemperedConstituents` with the normalized exponent criterion gives
the hypotheses of `realizesWithModel`. This gives a family of tempered
representatives of the induced traces with an inner model at every twist.

For these representatives, fix a weighted family, a test function and any
allowed face data. In `DescentGeometry.from_weights` let

$$
g(\nu)=\sum_Z G.\mathrm{factor}(Z)\, H.\mathrm{value}(\tau,Z,\nu).
$$

Each summand is continuous by the single-Levi theorem on that face.
Choose a common open subgroup small enough for `simultaneousFaces`, inside
the compact subgroup of the composite base chart, with the test function
bi-invariant. On a dense open set of twists a single compression at this
level gives all the indicated face values. Its scalar family is a germ.
`leviWeights` gives the weight of the induced family and `determinant_sum`
identifies it with $g(\nu)$. Terms with zero determinant impose no
restriction in this identification.

At any inner twist, use its inner model and continuity in the outer
parameter from the single-Levi theorem. `shiftedStageWeight` applies to
the dense comparison just obtained and gives the outer weighted trace at
zero equal to $g(\nu)$, including at singular inner twists. Substituting
this equality back into the dense comparison gives the required common
germ with precisely that trace as induced weight.

`virtualWeightedFromBlocks` uses the existence part of block regularity.
The resulting linear map on the trace span, or the zero map in the
vanishing case, computes the outer weighted family at zero. Consequently
any other representatives of the induced traces have the same weighted
values there.

If the innermost character is inadmissible, central vanishing supplies
induction data and makes the induced distributions zero for every choice
of such data. The zero trace gives a realization. The trace-span argument
annihilates every realization, and every allowed face family also vanishes.
The zero chamber germ on the entire torus has the required induced and
relative weights, and both sides of the determinant formula vanish.
