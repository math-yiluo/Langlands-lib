# Transport of the Harris CM Betti coefficient sheaves

The functor `cmHarrisComplexPointTower` uses
`cmHarrisInverseOppositeLevel` to index the complex quotient tower
`C.tower` by the small CM levels. A transporter with opposite
element \(\operatorname{op}(a^{-1})\) acts by right translation by
\(a\) on the quotient. `cmHarrisComplexTransportLift` implements this on
the product \(C.\mathrm{Domain}\times G(\mathbb A_f)\) before taking the
quotient, by \((x,g)\mapsto(x,ga)\). The lift respects the quotient map
and composes by multiplication of the ordinary elements.

On the presheaves of `cmHarrisLocalSystem`, a section over an open set
pulls back by precomposition with this lift on the preimages of the
open set. This preserves local constancy by continuity. If a pair in
the source preimage is related by a rational element and a right level
element \(k\), its lifts are related by the same rational element and
the target level element \(a^{-1}ka\). This proves equivariance of
`cmHarrisLocalSectionsPullback`. For right translation by an element
of the same level, equivariance with rational element \(1\) gives
invariance of section values.

The section maps commute with restriction, giving
`cmHarrisLocalPresheafPullback`. Sheafification extends this map to
`cmHarrisLocalSystemPushforwardMap`, from the target local system to
the direct image of the source local system. It agrees with the
presheaf formula after precomposition with the sheafification unit.
The inverse-image adjunction gives
`cmHarrisLocalSystemPullbackMap`, a morphism from the inverse image of
the target local system to the source local system.
