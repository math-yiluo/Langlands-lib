# Compact diagonal characters from the inducing action

For a complete linear flag over \(K=\mathbb R\) or \(\mathbb C\),
`phaseEntries` sends a tuple of field units \(x_i\) to the diagonal
matrix with entries \(x_i/\|x_i\|\). The complete flag description
of the zero Levi shows this gives an element of that subgroup. The
map is a continuous homomorphism. It fixes the tuple of entries of
any diagonal element of the zero Levi (`phaseEntries_eq`).

Assume the restriction of the full Levi representation to the zero
Levi is irreducible and unitary. Compose the zero Levi character of
`ArchimedeanFlagStabilizer` with `phaseEntries` to get `phaseCharacter`.
Restrict this to the \(i\)-th coordinate, keeping all other coordinates
one, and lift to complex units. The resulting `entryCharacter` is
unchanged by passing to the phase of its argument. The theorem
`hasEntryCharacters` factors each diagonal tuple as the product of
its individual coordinates. Applying the character and using the
scalar action of `flagCharacter_onZero` yields the coefficient
identity in `HasEntryCharacters`.

`glReal_entryCharacters` and `glComplex_entryCharacters` start with
an irreducible unitary representation of the full diagonal Levi.
The split action gives irreducibility on the zero Levi and unitarity
restricts to it. Apply the real or complex character classification
to each coordinate and evaluate at its phase. This removes the
radial factor, leaving real parity or complex angular weight. Thus
the action has character data of exponent zero as required in
`ArchimedeanEntryProduct`. The split parameter of the original
representation is separate and need not vanish.

This derivation isolates the compact characters used to evaluate the
normalization of AGIKMS v3 §1.7, pp. 24–25, in the complete linear case
of Theorem 1.8.1, p. 27.
