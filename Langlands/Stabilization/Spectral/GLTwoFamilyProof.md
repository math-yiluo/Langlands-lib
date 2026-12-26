# The proper family for ordinary and pinned $GL_2$ over $\mathbb Q$: proof

`glTwoFamily` proves [`GLTwoFamilyStatement`](GLTwoFamily.md). The pair of
Borels is the measured data of
[`GLTwoBorelsProof`](../../TraceFormula/TwistedDiscrete/ProperLevi/GLTwoBorelsProof.md):
the induction data `inductionData`, the upper Borel `X`, the lower Borel `Y`,
their compatibility `compatible` and the two exchanges `ordinary` and `pinned`.
The auxiliary lemmas are private and live in the namespace `TwoFamily`.

## Rational points and the diagonal subgroup

The injection `pr` sends the rational points of `GLTwo.G` into the rational
subgroup $\Gamma$ of the adelic points, and every element of $\Gamma$ is in its
image. By `pr_image`, `pr` carries the rational points of the range of a Levi
inclusion onto its `parabolicLeviRationalImage`. In particular (`pr_torus`) it
carries the block Levi of the weights `blockShapeWeight GLTwo.blocks`, which
are distinct (`wt_inj`), onto the rational Levi image $L$ of the upper Borel.
Under `rationalPointsEquiv` with invertible rational matrices, membership in
this block Levi is diagonality (`mem_torus`), and the exchange `GLTwo.w` is the
permutation matrix `Langlands.TraceFormula.Ordinary.GLTwo.w` (`exchange_matrix`).

The matrix results `w_not_mem` and `normalizer_cases` of
`Langlands.TraceFormula.Ordinary.GLTwo` then give the first three conclusions:
the exchange $w$ is not in $L$ (`exchange_out`), hence $L\ne\Gamma$ (`proper`),
and an element of the rational normalizer of $L$ lies in $L$ or in $Lw$
(`cases_normalizer`).

## Covering

Let a rational parabolic with a rational Levi have Levi image different from
$\Gamma$ (`cover`). `DynamicLeviConjugacy.exists_cocharacter_parabolic_levi`
writes the Levi as the centralizer of a cocharacter.
`cocharacterMaximalSplitTorus` puts the cocharacter into a maximal split
torus, and `maximalSplitTorusConjugacy` conjugates that torus onto the diagonal
torus by a rational point $g$. By `centralizer_diagonalCocharacter`, the
conjugated Levi is the block Levi of the coordinates $a$ of the transported
cocharacter. If $a$ took the same value twice, this block Levi would be the
whole group and the Levi image would be $\Gamma$. So $a$ is injective, and
`mem_blockLevi_iff_isDiag_of_injective` identifies the block Levi with the
diagonal subgroup. Conjugation by `pr g` therefore carries the given Levi image
onto $L$. The index type is `Unit`, so the covering index is unique.

## Transports

For the identity and for `GLTwoTransfer.pinned`, `transport_one` shows the
following. The automorphism is a geometric twist, of order one or two
(`Pinned.theta_sq`). The identity lies in the twisted normalizer of $L$. There
is a transport from `X` to `X` at $1$ and a transport from `X` to `Y` at the
exchange. For the pinned automorphism the transport at $1$ uses the restrictions
`θB`, `θM` and `θU` of $\theta$ to the upper Borel, the diagonal and the
radical. That $\theta$ preserves $L$ follows from `mem_levi_θ`. The transport at
the exchange is built from `ordinary` or `pinned` and from the identification
of the adelic action of the exchange in `glTwoTransfer`.

An element $d$ of the twisted normalizer gives $d\cdot 1^{-1}$ in the rational
normalizer (`mul_inv_mem_rationalNormalizer`), so $d\in L$ or $dw^{-1}\in L$.
`adjust` turns a transport at $d$ into a transport at $rd$ for $r\in L$. It
lifts $r$ to a rational point $m$ of the target Levi, composes the ambient,
parabolic and Levi isomorphisms with the inner isomorphisms of the images of
$m$, and obtains the isomorphism of radicals from the uniqueness of the source
of a closed subgroup with given range (`sourceIsoOfRangeEq`). `targets`
combines the two cases. The family chooses such a target Borel and transport for
the representative `out` of each twisted class, and `TransferSquare.radical_mem`
gives the required equality of unipotent images.

## Norm one and characters

Every rational Levi image lies in the norm-one subgroup
(`rationalSubgroup_le_normOneSubgroup`). The character logarithm vanishes on
the unipotent radical (`characterLog_eq_zero_of_isUnipotent`), so its adelic
image also lies there (`radical_norm`). Hence the subgroup they generate lies in
the norm-one subgroup. Since $\omega=1$, the continuity, rationality and
triviality conditions on the character hold. The sole member of the family has
Levi image $L$ and the unipotent image of the upper Borel by definition.
