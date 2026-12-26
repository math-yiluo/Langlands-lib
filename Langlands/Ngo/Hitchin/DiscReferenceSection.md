# Using a frame on the full disc

The passage between a reference Higgs pair and the local model in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §4.15, involves choices of
local trivializations. Here the local model uses the twisted scheme of
fields with fixed characteristic. A frame of the underlying torsor on the
full disc supplies all the field data of `DiscFixedCoordinates`.

## Existence over a geometric disc

`smoothDiscSection` applies to a scheme torsor in the fppf topology under a
smooth affine group over the power series ring of an algebraically closed
field. Affineness of the torsor gives quasi-compactness. The torsor shear
identifies its base change along itself with the base change of the group,
so smoothness descends by `IntegralTorsorPoint.smooth_of_isIso_leftSMul`.
Surjectivity provides a point above the closed point. Local finite type and
algebraic closedness then give a rational point of the special fibre. The
power series ring is Henselian and constant coefficient is surjective, so
`HenselianSections.exists_section_of_smooth_of_surjective` lifts this rational
point to a section over the whole disc.

## Restriction to the puncture

For an arbitrary coefficient ring, take a frame `q` on the disc of the
reference bundle. `referenceField` composes `q` with the pullback of the
reference field map. On extending coefficients and restricting to the
puncture, `punctureFrame` views the frame from the open side of the patch.
The two `changeLeg` maps compose to the identity, as checked on underlying
schemes. Thus `punctureFrame_point` recovers the restricted frame and
`punctureFrame_field` follows by naturality of the slice adjunction.

`coordinatesAtSection`, `fieldsAtSection` and `fibreAtSection` apply the
group and field comparisons and the terminal invariant criterion to this
agreement. These constructions take the frame as input. Existence on a
geometric disc does not provide a canonical frame or imply existence over
every coefficient algebra.
