# Fixed-character automorphic forms on the Harris quotient

The spectral action in Kottwitz (1992), §§3–4, uses the inverse
character on the positive real scalars. `kottwitzPositiveScalarCharacter`
restricts that character to the scalars acting in
`automorphicCharacterForms`.

`kottwitzAutomorphicQuotient` restricts such a form to
\(G_1\times G(\mathbb A_f)\) and divides its values by the finite
scale character. The product formula and rational invariance give
left invariance of the resulting function under the rational
subgroup of the quotient. Reconstruction on the real group uses
the inverse scalar character and proves injectivity.

The finite right translation on forms maps to right translation
of quotient functions multiplied by the character of the
translating element. This identity follows by evaluating both sides
on a quotient representative and using multiplicativity of the
finite scale character.
