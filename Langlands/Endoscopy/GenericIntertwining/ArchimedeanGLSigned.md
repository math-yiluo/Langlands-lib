# Signed changes and imaginary twists of tempered GL blocks

The change of Levi and the imaginary parameter in AGIKMS §1.7 act on
the GL factors of §2.5. This module combines the individual GL operations
on a given irreducible unitary tempered Hilbert block with their effects
on a chosen parameter. The exponent is measured in the target block.

`D.followedBy E` pulls the action back by the composite of the two
substitutions. Its scalar at \(g\) is
\(\chi_E(g)\chi_D(\alpha_E(g))\). Multiplication of the two smooth
characters is smooth, and the corresponding Hilbert action equals the
successive changes by associativity of scalar multiplication.

## Real blocks

`realSigned n dual t` optionally pulls back by inverse transpose and
then twists by \(|\det|^{it}\). `IsRealMatrixParameter.signed` gives
both temperedness of the changed block and a parameter in coordinates
where its value at every real Weil element \(w\) is
\[
  |w|^{it}\Phi(w) \quad\text{or}\quad |w|^{it}\,{}^t\!\Phi(w)^{-1},
\]
according as the dual switch is off or on. Here the scalar uses
`RealWeil.norm`, in particular also on the nonidentity component.

To retain these exact coordinates, `isL_realWeilMatrix` proves
admissibility for **any** basis of the bounded list model. Every integer
power of a Weil value lies in the compact closure of the image, giving
semisimplicity by `ClassicalAdjoint.isSemisimple_of_zpow_mem`.
Conjugating a diagonal restriction to the complex Weil subgroup gives
continuity there, hence on the real Weil group. The Deligne entries are
constant. Thus `exactTwist` and `exactTranspose` can use the bases from
`realWeilMatrix_twist` and `realWeilMatrix_duality` directly, with the
corresponding Hilbert list comparisons. Applying the two comparisons in
sequence gives the stated result.

## Complex blocks

`complexSigned` independently permits field conjugation and inverse
transpose before the twist by \(\lVert\det\rVert^{2it}\).
`complexSigned_parameter` applies the Hilbert and temperedness lemmas for
each operation in that order. On `signedCharacters` the argument of
each character is conjugated if requested. Duality inverts the characters
and reverses the list. The last step multiplies each character by the
imaginary power of `complexNorm`.

`glParameter_signedCharacters` expresses the resulting diagonal matrix as
that scalar times a fixed conjugate of the original matrix or its inverse,
evaluated at the chosen argument. The identity matrix suffices without
duality. In the dual case `glParameter_inverseCharacters` accounts for
the reversed ordering. These two independent switches include the
conjugate-dual operation on a complex block in a real unitary Levi.
