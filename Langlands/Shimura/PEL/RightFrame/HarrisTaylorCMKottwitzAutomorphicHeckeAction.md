# Finite Hecke action in the compact quotient realization

`quotientFiniteRepresentation` is the action of the finite adelic
factor on the quotient Hilbert space after extending the adelic
action at the inverse split central character. At a compact finite
level its fixed vectors are `quotientLevelFixed`.

The finite factor of Kottwitz (1992), §4, equation (4.1), acts by
the Hecke coset sum with the chosen coefficient ring homomorphism
to \(\mathbb C\). After `changeCoefficientRing`, the ordinary
Hecke action for `quotientFiniteRepresentation` is
`finiteScaleTwistedHeckeSum`. The identity follows by evaluating the
action on each coset representative and summing the mapped coefficients.
This identity concerns the Hecke coset sum only. The integrated finite
test agrees with that sum on vectors fixed by a compact open level
\(J\) of Haar volume one, which is the normalization in
`integral_compactFiniteTest_apply_fixed`.

`kottwitzAutomorphicL2Intertwiner` realizes the fixed-character
automorphic forms in the quotient Hilbert space with this finite
action. Restriction to level-fixed vectors intertwines the Hecke
operators by the naturality of `heckeAct`.
