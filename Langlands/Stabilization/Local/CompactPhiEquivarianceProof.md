# Proof of the compact equivariance identities

The theorem `compactPhiEquivariance` proves
`CompactPhiEquivarianceStatement`. Its two parts are the central
translation formula and the character multiplier formula. Each is
proved by comparing traces and applying separation. The argument
follows the reindexing and twist arguments in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.1.4(7)–(9),
pp. 944–945.

**Central translations** (the auxiliary lemma `central_value`). The
translate of the deep contour by an imaginary parameter avoids the
common divisor. On it, the central translation input of `CentralData`
supplies the reciprocal monomial at $H$. An imaginary twist contributes
the inverse phase at $H$. Monomials multiply by adding lattice indices
(the auxiliary lemma `monomial_sum`). So the integrand at $x$ for the
translated test is the original one at $x+H$, times the scalar
$c/\operatorname{phase}_H(\mu)$. Invariance of the weights under $H$ gives
the same relation for each summand. Translation by $H$ is bijective on
the lattice, so summation gives the identity for the compact character.
This is MW's change of variables $X \mapsto X - H$, with hypothesis (7)
removing $H$ from the weights. Compare with the given trace of the
translated output representative and apply separation.

**Character multipliers.** `MultiplierData` supplies a second family
$j$, a parameter $\nu$ and a scalar $c$. `Relabels.equal` applies to the
family precomposed with the test multiplier and to the rescaled family
$j$. It identifies the compact character of the multiplied test with
that of $c\,f$. Linearity of the compact character (the first part of
`compactCharacter`) brings the scalar outside. The assumed
transformation of the induced trace and separation give the claimed
equality.
