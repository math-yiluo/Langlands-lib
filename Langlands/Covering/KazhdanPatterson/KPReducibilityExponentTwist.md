# Real determinant twists and the genuine cuspidal reducibility exponent

The character `ν` of the covering group is the residue-normalized determinant
absolute value pulled back along the covering projection. The isomorphism
`kpRealPowerTwistAddIso` identifies the twist by `ν^s` of the twist by `ν^t`
with the twist by `ν^(s+t)`. It is the identity linear map on the genuine
representation, justified by the addition law `realPowerTwist_add` for real
powers of `ν`.

`IsKPReducibilityExponent.realPowerTwist` concerns the positive exponent of
Proposition 6.10(2) for a supplied base representation. If `s` is such an
exponent for a genuine representation `ρ` of the rank-`r` cover, it is also one
for the twist of `ρ` by `ν^a`, for every real `a`. The proof takes a tensor `τ`
of the two blocks `ν^a ρ` and `ν^t ν^a ρ`, with ambient central character `ω`.
It twists the Levi action of `τ` by `ν^(-a)` on both blocks and multiplies `ω`
by the restriction of the same character. The metaplectic tensor twist formula
`IsGenuineMetaplecticTensorProduct.blockRealPowerTwist` shows that the result is
a tensor of the twisted blocks. The block isomorphisms
`kpRealPowerTwistNegCancelIso` and `kpRealPowerTwistAddIso` identify those blocks
with `ρ` and `ν^t ρ`, and `IsGenuineMetaplecticTensorProduct.of_block_isos`
carries the tensor property across. The original criterion at `t` then applies.
The irreducibility comparison
`kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff` of the module
`KPRealPowerTwistComparisons` returns the criterion to `τ`. This allows a change
of origin on the cuspidal line in Definition 7.1.

The proof follows the twisting identities of the normalized parabolic functors
in Kaplan, Lapid and Zou, §5.1. The statement is a consequence of Proposition
6.10(2) and is not stated separately in the paper.

E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), doi:10.1090/ert/659. See printed pp.
1067–1068, 1081–1082 (PDF pp. 27–28, 41–42).

The composite-twist isomorphism comes from [Real twist transport](KPRealTwistTransport.md).
