# Stable distributions with the full auxiliary character

In Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29 and 36–39, the supplementary case of (3.2′) uses the character
on the entire preimage of the prescribed centre in the auxiliary
extension. The stable geometric distributions `stableGeom Y` already use
the kernel character. This module restricts them to the full character
and shows that their action on compact orbital classes determines their
action on almost compact classes of that character.

The height chart `D` on the extension and the chart `H.chart` used for
the stable slices are related by `H.FullHeight D`. In `saturation_iff`
two points have heights in the same orbit of the lifted centre for one
chart exactly when they do for the other. A full height equality gives a
slice height equality directly. For the reverse implication `FullHeight.same`
supplies an additional translation in the kernel, which is itself in
the lifted centre.

Thus a cut in `D` gives a test compact modulo the full centre retaining
exactly the desired orbit of slice heights. If the chosen slice height
is unoccupied its entire orbit is unoccupied and the zero test works.
`compact_orbit` passes the resulting indicator formula through the
quotient defining each stable slice.

`projectCharacter` restricts the stable pairing to `compactOrbital`.
`pairing_zero` proves that every distribution in its kernel vanishes
on `orbital` as well. The nonzero terms for a fixed almost compact
class are supported on finitely many slice heights by `finite_slices`.
Subtracting the compact orbit cut deletes one of these heights and
introduces no others. Induction gives the vanishing.

`characterGeom` is the image of restriction. `extendCharacter` factors
the pairing through the kernel and identifies the quotient with this
image. The extension agrees with the pairing on any lift and recovers
the given functional on compact classes. In characteristic zero these
extensions separate full-character classes by `pairing_ext`.
