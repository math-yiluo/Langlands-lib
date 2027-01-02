# Full diagonal characters and the split parameter

For the complete flag in \(\mathrm{GL}_n(K)\) with \(K=\mathbb R\) or
\(\mathbb C\), `HasDiagonalCharacters` means that each diagonal element
acts on the inducing space by the product of the given characters of
its entries. This condition covers the positive real coordinates too.

`diagonalEntries` is the continuous homomorphism from the product of
field unit groups to the Levi defined by the diagonal matrix. For an
irreducible unitary representation of the full Levi, `diagonalCharacter`
restricts the scalar action `flagCharacter` along this homomorphism to
the individual field factors. The restriction to the zero Levi is
irreducible by the split action, as needed to form `flagCharacter`.
Factoring a tuple into its single coordinates proves
`hasDiagonalCharacters`. Applying the character classification gives
`glReal_diagonalCharacters` and `glComplex_diagonalCharacters`.

Now take **any** such presentation by real or complex character data
and denote the exponents by \(u_i\). On the positive element \(e^x\)
the character at \(i\) has value
\[
  \exp\bigl(u_i[K:\mathbb R]x\bigr).
\]
Indeed, `SplitRadial` separates off a phase, which is one here, and
the logarithm of the positive real exponential is \(x\). By
`split_entries` the group exponential of a split element \(X\) has
entries \(\exp(\operatorname{Re} X_{ii})\). Multiplying the radial
values gives the split action for `entryParameter u`. Uniqueness of
the split parameter followed by `entryCoordinates_entryParameter`
therefore gives
\[
  \operatorname{entryCoordinates}(\operatorname{phaseParameter}(\pi))_i=u_i.
\]
The theorems `glReal_diagonalExponents` and `glComplex_diagonalExponents`
use the real dimension one and two respectively.

This is a coordinate calculation for the twists in AGIKMS v3 §1.7,
pp. 24–25, in the complete linear flag case of Theorem 1.8.1, p. 27.
It relates the parameter of the normalized induction to the exponents
of the inducing characters with the normalized field absolute value.
