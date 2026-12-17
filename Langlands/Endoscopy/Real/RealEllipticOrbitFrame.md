# One elliptic frame from the full real orbit

`EllipticClifford.OrbitFrame` means that a single functional in the full real
special orthogonal orbit admits `CommonFrame`. In particular all target
expansions use the same source chart, spin lift and splitting cycle.

For positive rank, `orbitFrame` takes a real signed chart with complexification
$E$, a compatible square root $R$ of the parameter of the form, and strictly
decreasing positive integral weights $w$. It assumes that the Whittaker
covector belongs to the asymptotic cone of the real special orthogonal orbit
of `differential R E w`, with the weights cast to the reals. It concludes that
the signs of the original chart alternate and that `OrbitFrame` holds.

## Construction

This is an internal extension of `commonFrame` to the orbit in
`EllipticClifford.specialOrbit`. The proof first uses `translate_inCone` to
obtain one translated functional $F$ for which the conjugations in the limit
lift to real spin elements. Let $a$ be a complex spin lift of the real special
isometry used to form $F$. If $b$ lifts the oriented input frame, then
$a^{-1}b$ represents $F$ with the original Cartan element. Its columns have
the same signs because the vector image of $a^{-1}$ is real. The proof uses
the paired transpose to check this reality condition.

`align_of_translate` expresses $F$ via the Killing form. The signed columns
make the corresponding Lie element real after multiplication by $-i$.
`InCone.meets` uses local saturation to put the orbit in contact with the
principal section. `EllipticCorner.of_meets` forces the signs and
`EllipticAlignment.of_meeting` produces the alignment. As in `commonFrame`,
the based source is obtained before choosing a compatible target chart,
Weyl sections or auxiliary signs. The asymptotic cone membership itself is
an input to this argument.
