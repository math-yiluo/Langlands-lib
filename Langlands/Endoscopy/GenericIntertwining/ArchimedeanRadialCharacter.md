# Radial part of a split adjoint character

`TrivialOnRadii` tests whether a scalar function on the complex Weil
group equals one on the positive real subgroup. For the real Weil group
the test is applied after restriction along `RealWeil.ofComplex`.

For any `ComplexCharacterData` with exponent \(s\), `exponent_zero_iff`
identifies \(s=0\) with triviality on the positive real subgroup of
\(\mathbb C^\times\). The test \(z=\lVert z\rVert\) selects precisely
that subgroup because \(z\) is a unit. In the polar formula the angular
power is then one. If the character is trivial there, evaluation at
\(z=\exp t\), for real \(t\), gives
\[
   \exp(2ts) = 1 .
\]
The derivatives at zero are \(2s\) and zero. Conversely, setting \(s=0\)
in the polar formula proves triviality directly.

Fix a standard classical Levi \(L\) with full split centre and a fitting
split twist. Let the first set of a weight path \(P\) lie in
`positiveWeights L`, and take a positive absolute coroot \(\alpha\)
whose restriction lies in `P.P₁`. Assume a bounded parameter and the
singleton equality of `ArchimedeanBlockRanks` at that restriction, for a
character with exponent of real part zero. Write \(A_\alpha(w)\) for
`Parameter.rootValue`, the product of the block determinants to the
powers \(\alpha_i\).

* For the complex Weil group with trivial component,
  `complex_radial` gives \(s=0\) exactly when \(A_\alpha(z)=1\) for
  every positive real \(z\).
* For the real Weil group with `component`, `real_radial` gives \(s=0\)
  exactly when \(A_\alpha(\mathrm{ofComplex}(z))=1\) for all such \(z\).

Both equivalences use the determinant identifications of
`ArchimedeanSplitCharacter`. In the real case `complexRestriction`
pulls the character back by the complex norm, which is the restriction
of the real abelian coordinate. The squared norm in this pullback gives
the same exponent in the complex polar convention.
