# The regular Harris point count from markings of fixed points

`MarkedFrameReverseStatement` fixes the same data as
`MarkedFrameRealizationStatement` through the two rational comparisons.
The tame level is sufficiently small, the away test has regular support at
an auxiliary place and is nonzero on the double coset of the ordinary
label $g$. The correspondence uses $\operatorname{op}(g^{-1})$. The test
at $p$ has the specified hyperspecial level and positive model Frobenius
power at the given reflex place.

For a regular index $i$, fix a virtual datum $Z_0$ and comparisons with the
away and twisted entries of the chosen triple. Use `fixedPointDieudonne v`
at $p$. For **each point** $z$ of `fixedPointIsogenyClass` for $i,Z_0$,
the assertion asks for a pair $x$ of admissible conjugators with a
`MarkedFrame` for $x,z$. One rational marking must give both the source
level orbit in the away frame and the integral lattice test in the
crystalline frame, including the coefficient Frobenius shift. The marking
intertwines the action and Frobenius and preserves the polarization up to
a rational scalar. This is the point-to-frame hypothesis of
`MarkedFrame.isogenyClassEquiv`. The other hypothesis asks for a point for
each pair of conjugators.

`RegularCountAssemblyStatement D C P compatibility h ρ` asserts that this
point-to-frame statement implies `HarrisKottwitzRegularPointCountStatement`
for the indicated Harris data and coefficient representation. It retains
the irreducibility hypothesis over the algebraic closure of the coefficient
field. The conclusion includes finite support of the regular terms and
the formula for the weighted fixed-point traces divided by the transport
scalars. It uses the conjugated reflex embedding, mass one for the ordinary
tame subgroup and the extension hyperspecial subgroup, and counting
measure on the rational centralizer. The ambient Hasse factor multiplies
the whole sum. The relative factor multiplies the finite centralizer
covolume, orbital integrals and character in each term.

## Origin

This is an internal reduction of the Library's regular count through the
parametrization of each regular fibre. It isolates the direction of the
single-isogeny-class description in Kottwitz, *Points on some Shimura
varieties over finite fields*, JAMS **5** (1992), §16, pp. 429–434, that
assigns coordinates to a marked point. The Hasse factors and assembly
correspond to Lemmas 17.2 and 18.1 and §19, (19.2)–(19.5), pp. 435–442.
Both directions of the parametrization use the Library's right-frame
conventions. The conditional statement concerns the regular
Harris specialization with the finite covolume of `RegularTripleOrbitalData`.

Source `kottwitz-1992-points-shimura-finite-fields`, SHA-256
`c7cede3d0a5e201068e6100acbb3832adb67767d69248ec65458e7cc74ee46f1`.
