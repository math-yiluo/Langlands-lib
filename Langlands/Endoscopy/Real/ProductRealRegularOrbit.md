# Freeness of the real Weyl action

For connected real points, fix a compact Cartan and a positive system.
The Weyl maps of `EllipticCartanWeylAverage` on its $ρ$-cover compose in
reverse order. Precomposition therefore gives a left action on cover
characters. `regularOrbit` embeds the real Weyl group into the cover
characters by translating a character with regular differential.

To prove `translate_stabilizer`, choose a normalizer representative $n$
of a stabilizer element. The differential of the translated character
is the original form precomposed with the inverse adjoint action, by
`isRhoCoverDifferential_comp_rhoCoverWeylHom`. Compactness makes the
split Lie algebra zero, so the comparison of differentials on the
intersection with the norm-one Lie algebra applies to the entire Cartan.
Consequently $n^{-1}$ fixes the regular parameter. The theorem
`fixesCartanParameter_iff_of_regular` from `ComponentCartanBound` makes
it centralize the Cartan pointwise, which kills its class in the real
Weyl group. Applying this to the difference of two group elements proves
`translate_injective`.

For a frame with linearly independent forms, `Frame.weightForm_regular`
uses realization as a signed placement and the standard coroot table.
The differential calculation in `ProductRealEllipticCharacter` now
proves `Frame.ellipticCharacter_free` for every signed exponent of the
discrete sum. For a matching orthogonal section,
`Frame.EllipticParameter.free` follows by translating to the particular
oriented exponent given by `ellipticParameter_iff_oriented`. This gives
uniqueness of a real Weyl transporter between fixed characters whenever
one exists.
