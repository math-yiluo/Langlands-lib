# Rational points of norm characters

Let \(l/k\) be finite and let \(D\) be an affine group scheme locally of
finite type over \(l\). For a rational character \(\chi\) of \(D\),
`rationalCharacterEval_weilNormCharacter` evaluates
`AffineWeil.normCharacter` on a \(k\)-point \(x\) of \(R_{l/k}(D)\) as
\(N_{l/k}(\chi(x_l))\), where \(x_l\) is the corresponding point of
\(D(l)\).

The proof uses the coefficient formula of
`AffineWeil.normCharacter_affineUnits`. For the terminal coefficient
algebra the tensor norm identifies with the field norm through
\(l\otimes_k k\simeq l\). This follows by the tensor symmetry,
the left unitor, and invariance of the determinant norm under algebra
equivalences. Naturality of `Gm.affineUnitsEquiv` then identifies the
evaluated unit with the character value at \(x_l\).

`weilNormPullback` composes the norm character with the Weil transpose
of a homomorphism \(f:C_l\to D\). Its value on \(z\in C(k)\) is
\(N_{l/k}(\chi(f(z_l)))\) by naturality of character evaluation and by
`weilRationalPointsEquiv_weilLiftHom`. These identities supply the
character calculation for the normalized centralizer translations in
the building comparison of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Proposition 9.11.1(1).
