# The sign coordinates and descent maps

`Langlands.Endoscopy.Cover.EndoscopicSL2.splitDescent` proves the
[elliptic specialization of descent](EndoscopicSL2Descent.md). This
implements the two restrictions of the character in Kaletha,
*Covers of reductive groups and functoriality*, §4.5, Proposition 4.5.1
and Remark 4.5.2, and the resulting change of functions in §4.7.

## Exact sequences

The units of $\mathbb Z$ map isomorphically to $\mu_2(\mathbb C)$
because each square root of one is $1$ or $-1$. Composing `rootSplit`
with this isomorphism on the second coordinate gives `coverCoordinates`.
The first coordinate is projection and the second is the lift sign.
Taking the inverse image of $(1,a)$ defines `coverInclusion`, so
exactness follows by applying the coordinates. For `inducedExtension`,
injectivity follows from the field inclusion, the kernel formula from
`hilbertMap_eq_one_iff` and surjectivity from `hilbertMap_surjective`.

Every `coverInclusion` value is a `rootKernel` value by
`rootCover_cases` and projection. Conversely every `rootKernel` value
lies in the image by exactness. The kernel sign formula and $a^{-1}=a$
therefore identify the two transformation laws in `sign_space`.
Commutativity gives the corresponding equality `scalar_space` for
scalar translations. After `swapLifts` exchanges the two factors, the
restriction to the cover kernel follows from `sign_inclusion` and the
scalar restriction is `auxiliaryMu_center`. The function formula is
`auxiliaryComparison_apply` on the exchanged pair.

## Continuity

If $\chi$ is continuous, its descent to the orbit quotient is continuous
by the quotient map criterion. Thus `rootChi` is continuous by composition
with the second projection. The identity `rootChi_comparison` expresses
the lift sign as its product with the inverse restriction of $\chi$
along the first projection. This proves continuity of both coordinates.
The inverse sends $(z,a)$ to the product of the section at $z$ and
`coverInclusion` at $a$. The section uses the continuous quotient map
and the kernel is discrete, giving continuity of the inverse.
Finally `chiGenuine` restricts `rootChi` to the kernel, where
`rootChi_kernel` and `liftSign_kernel` give the same norm weight, and
`muGenuine` combines the continuous lift sign with the inverse of the
continuous twist on the other coordinate.

## Assembly

`splitDescent` takes `coverExtension`, `inducedExtension` and
`swapLifts` as the two extensions and the pullback identification. The
formulas for the maps hold by definition or by `sign_inclusion`. For each
twist $\eta$ the comparing character is `comparing` for $\eta^{-1}$, the
anti-genuine spaces are `sign_space` and `scalar_space`, and the function
formula is `auxiliaryComparison_apply`. For continuous χ-data the
homeomorphism is `coverHomeomorph`, and the two genuine characters are
`chiGenuine` and, for continuous $\eta$, `muGenuine`.
