# The real central character of the Harris coefficients

`hasCentralCharacter_coefficientRepresentation` proves
`HarrisKottwitzCoefficientCentreStatement`. For a finite-dimensional algebraic
coefficient \(\rho\) over \(L\) whose action on \(\mathbb C\otimes_L W\) is
irreducible on the complex points, the real coefficient action has a scalar
character \(\chi:Z(G(\mathbb R))\to\mathbb C^\times\). The theorem uses the
actual group centre and the coefficient action in
`HarrisKottwitzRealTestsStatement`.

Let \(z\) be a central real point and write \(z_A\) for its algebra coordinate.
If \(X\) is skew-adjoint for the real involution, its exponential curve lies
in the real group. Since \(z_A\) commutes with the curve, differentiating
after applying each real basis coordinate shows that \(z_A\) commutes with
\(X\). The proof uses `hasDerivAt_realExp_smul` for each coordinate composed
with left or right multiplication by \(z_A\).

Choose \(k\) in the CM field with \(k\ne\overline{k}\).
The image of \(k-\overline{k}\) in the real algebra is a central skew-adjoint
unit \(j\). For any algebra element \(x\), both \(x-x^*\) and \(j(x+x^*)\)
are skew-adjoint. Cancelling \(j\) gives commutation with \(x+x^*\).
Adding the two parts and dividing by two gives commutation with \(x\).
In the complex scalar extension, commutation follows by checking pure
tensors and extending by addition. The real point therefore maps to a
central complex point in the group that acts on the complexified coefficient.

The image of a central complex point acts by a self-intertwiner of the
irreducible coefficient. Mathlib's
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`
identifies that endomorphism algebra with \(\mathbb C\). Composing the
real centre's action with the inverse identification gives a monoid
homomorphism into \(\mathbb C\). Its inputs form a group, so the scalar
values lie in \(\mathbb C^\times\), as expressed by `MonoidHom.toHomUnits`.

The resulting character is the character of the coefficient on the real
centre used to specify the contragredient character in R. Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), printed p. 657 (PDF p. 5).
[Original article](https://doi.org/10.1007/BF02100620)
