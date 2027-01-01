# Stable distributions with the full auxiliary character

In Arthur, *A stable trace formula III. Proof of the main theorems*, §3,
pp. 28–29 and 36–39, the supplementary case of (3.2′) uses the character
on the entire preimage of the prescribed centre in the auxiliary
extension. The stable geometric distributions `stableGeom Y` already use
the kernel character. This module restricts them to the full character
and shows that their action on compact orbital classes determines their
action on almost compact classes of that character.

The height chart `D` on the extension and the chart `H.chart` used for
the stable slices are related by `H.HeightComparison D`. For a slice height
$x$, `HeightComparison.saturation` gives a finite set of full heights whose
translates by the auxiliary kernel describe that slice. The kernel
lies in the lifted centre. Taking all translates by the latter shows
that a point lies over the orbit of $x$ exactly when its full height
belongs to the union of the corresponding full height orbits
(`saturation_finite_iff`). Under the exact `FullHeight` condition,
`saturation_iff` identifies the two orbits using the full height of
any one point above $x$.

`compact_cut` multiplies the test by the indicator of this union.
The indicator is centrally invariant and the resulting test is almost
compact. Its support lies over the union by local constancy of the
height. Every support point can therefore be translated into the
support of the original test at one of the finitely many full heights.
The union of those compact bounds gives compactness modulo the centre.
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
