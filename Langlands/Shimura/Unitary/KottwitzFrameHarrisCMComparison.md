# Right-frame Frobenius roots for the Harris CM datum

For the Harris CM section, `frobeniusPerm_pow_fixes_harrisCM_iff` identifies the powers
of Frobenius that fix the distinguished complex embedding with the powers that preserve
the Hodge function. The proof factors every complex embedding through the normal closure
of the CM field inside `ℂ`. It chooses an isomorphism of the two algebraically closed
fields `Q̄_p` and `ℂ` that agrees with the inverse of the given embedding on this number
field. Conjugating geometric Frobenius by this isomorphism agrees with `frobeniusPerm`
on the embeddings. Its powers therefore act by rational automorphisms of `ℂ` on these
embeddings. The two inclusions between the Hodge stabilizer and the fixing subgroup of the
distinguished image in `Langlands.Shimura.Unitary.Reflex` give the equivalence.

`localDegree_eq_inertiaDegree_harrisCM` identifies the least positive Hodge-preserving
power with the minimal period of the distinguished embedding. At an unramified prime
this is the inertia degree, by `frobeniusOrbitsArePlaces_of_isUnramifiedAt`.
The rank hypothesis is `3 ≤ n` or the existence of another real embedding. In rank two,
the additional real place is used by the Hodge stabilizer calculation.

For an ordinary normalized Satake lift, `kottwitzFramePolynomialOf_harrisCMCharts`
applies the abstract right-frame characteristic polynomial formula for a fixed
Harris factor. The existing norm-cocharacter calculation gives each ordinary position
value to the first power, since the two degrees agree. The dual action takes its inverse
together with the inverse of the common torus pairing. The Tate factor is
`s^(f * (n - 1))`, using `hodgeDim_harrisCM` and `s^2 = p` from the choice of `s`.
The sum defining the Hodge dimension has a single nonzero term at the distinguished
real embedding.

This is an internal consequence of the right-frame dual action and Hodge signature
calculations in `Langlands.Shimura.Unitary.KottwitzFrameHarrisComparison` and the
Harris CM reflex calculation in `Langlands.Shimura.Unitary.Reflex`.
