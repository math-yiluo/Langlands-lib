# Vanishing of regularized values by spectral separation

The module `Langlands.Global.AdelicEisensteinRegularizedPairingValueVanishingReduction`
proves `eisensteinRegularizedPairingValueVanishing_of_exponentGeneralPosition_of_adjoint`.
It shows that `RelativeEisensteinExponentGeneralPositionStatement` and
`LeviRegularizedPairingCentreAdjointStatement` together imply
`EisensteinRegularizedPairingValueVanishingStatement`. This is the value-vanishing
step in the proof of Lapid's Proposition 5, printed p. 323, applied to the Levi
\(M_Q\) as on printed p. 324. Lapid observes that the regularized integral, if
defined, is an invariant sesquilinear form on the two induced representations.
Such a form does not exist for parameters in general position unless both
parabolics are the whole group. Jacquet, Lapid and Rogawski, *Periods of automorphic
forms*, J. Amer. Math. Soc. 12 (1999), §12, printed pp. 207–208, give the invariance
of the regularized forms and this argument for Eisenstein series. Provenance: derived.
The proof here uses the invariance only through one central operator of \(M_Q\) and
its adjoint (`LeviRegularizedPairingCentreAdjointStatement`). It does not use the
non-existence of invariant pairings.

## Choice of operators

The private lemma `exists_genericOperators_of_proper` combines two results. `relativeEisensteinGenericCentreOperators` (module
`AdelicRelativeEisensteinGenericCentreOperators`) gives a closed set \(S\) whose
complement is dense in the equal-ambient-component locus \(Y\). Off \(S\) it gives a
central operator \(z\) of \(M_Q\) that kills the continued series \(E_1(u_1)\) from the
proper parabolic. Its adjoint \(z^*\) fixes the twist of \(E_2(u_2)\) by
\(-\overline{c_1}-c_2\). Here \(c_k\) is the canonical split exponent of
\(E_k(u_k)\): the outer split part of \(\rho_{P_k}+u_k\). The uniqueness half of
`relativeEisensteinSplitExponent` shows that any split exponent \(x_k\) supplied
with a nonzero \(E_k(u_k)\) equals \(c_k\). The twist parameters are therefore
\(a=0\) and \(b=-\overline{c_1}-c_2\). They satisfy
\((a+x_1)+\overline{(b+x_2)}=0\).

When only the second parabolic is proper, the lemma applies the same result with
the two families exchanged. It pulls the exceptional set back along the swap of
coordinates. The locus \(Y\) is symmetric because the real root span is closed under
negation. The operator is then \(z^*\), and \(a=-\overline{c_2}-c_1\), \(b=0\). The
first input is fixed and the second is killed, since \((z^*)^*=z\)
(`adelicCenterAdjoint_involutive`).

## Assembly

The exceptional set is \((Z\cup S)\cup Y^{c}\), where \(Z\) comes from the
general-position statement. Its trace on \(Y\) is \((Y\cap Z)\cup(Y\cap S)\), which is
closed. Its complement is dense in \(Y\) by `subset_closure_diff_union`. The
threshold is the constant \(c\) of `leviRegularizedPairingSpectralCriterion`. It
does not depend on the compact set of parameters.

Fix a parameter outside the exceptional set and a regularized value \(v\) at
\(\omega=0\). If one of the two continued series vanishes there,
`leviRegularizedPairingZeroFactor` gives \(v=0\). Otherwise the general-position
statement gives polynomial constant-term expansions with nonzero relative cone
exponents. With the operators above, `leviRegularizedPairingSpectralCriterion` gives
\(v=0\). The target statement phrases the central-character hypothesis over the
standard Levi scheme, and the criterion phrases it over the Levi of the standard
parabolic family. These are the same group scheme, and the private lemma
`centralCharacter_familyLevi` converts one form into the other.
