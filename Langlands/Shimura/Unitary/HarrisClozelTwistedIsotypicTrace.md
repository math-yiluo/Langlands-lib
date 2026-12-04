# Clozel's twisted trace on the isotypic components of the division group

Let \(D\) be a central simple unitary datum (`CentralSimpleUnitaryData E F A n`): \(E\) is totally real, \(F\) is a totally complex quadratic extension of \(E\), and \(A\) is a central simple \(F\)-algebra of dimension \(n^2\) with an involution of the second kind. Suppose \(A\) is a division algebra (`D.IsDivision`) and its unit group scheme \(G_d\) (`divisionGroup`) over \(F\) is connected reductive. Let \(\theta\) be Clozel's involution of \(G_d(\mathbb A_F)\) (`divisionAdelicInvolutionContinuous D`), conjugate to \(u\mapsto\sigma(u)^{-1}\) for the involution \(\sigma\) of the datum, and let \(R\) be the right regular representation on \(L^2\) of the canonical quotient \([G_d]=A_{G_d}\,G_d(F)\backslash G_d(\mathbb A_F)\).

This module specializes `CanonicalTwistedIsotypicTrace` to this involution. It gives Clozel's twist \(I_\theta\) as a unitary operator with \(I_\theta R(g)=R(\theta g)I_\theta\), and writes the trace of the twisted convolution of a smooth compactly supported test function as a sum over the isotypic components of \(R\) fixed by \(I_\theta\).

## Declarations

- `divisionCanonicalTwistIsometry D hdiv hG` is the twist \(I_\theta\varphi=\varphi\circ\theta^{-1}\) on \(L^2([G_d])\) as a linear isometric equivalence. It is `canonicalTwistIsometry` for \(\theta\), with the hypotheses on \(\theta\) supplied by the Library lemmas `divisionAdelicInvolution_mem_normOneSubgroup_iff`, `divisionAdelicInvolution_mem_canonicalRationalSubgroup_iff`, `divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff` and `measurePreserving_divisionNormOneQuotientInvolution_symm`. The operator `divisionCanonicalTwistedIntegratedAction` of `HarrisClozelCompactTraceFormulas` is \(R(f)\circ I_\theta\) for this operator.
- `divisionCanonicalTwistIsometry_rightAction`: \(I_\theta(R(g)\varphi)=R(\theta g)(I_\theta\varphi)\) for every \(g\in G_d(\mathbb A_F)\) and \(\varphi\in L^2([G_d])\).
- `divisionCanonicalTwistedTrace_hasSum_isotypic`: let \(f\) be a smooth compactly supported test function on \(G_d(\mathbb A_F)\) (`IsAdelicTestFunction`) that is Haar integrable. Then there is a set \(\mathcal A\) of irreducible invariant subspaces of \(L^2([G_d])\) such that
  - \(L^2([G_d])\) is the Hilbert sum of the members of \(\mathcal A\), and each member is unitarily equivalent to only finitely many members;
  - the isotypic components \(C(b)\) (`unitaryIsotypicComponent`, for the unitary equivalence classes \(b\) of members of \(\mathcal A\)) are closed and form a Hilbert sum;
  - there is a map \(\tau\) of the classes with \(I_\theta(C(b))=C(\tau b)\) for every \(b\);
  - with \(T_f\) the operator `divisionCanonicalTwistedIntegratedAction D hdiv hG f`, that is \(R(f)\circ I_\theta\), and \(T_f|_{C(b)}\) its compression `summandCompression` to \(C(b)\),
\[
\operatorname{tr}(T_f)=\sum_{b\,:\,\tau b=b}\operatorname{tr}\bigl(T_f|_{C(b)}\bigr),
\]
    the sum converging as a `HasSum`.

## Proof

The first two declarations apply `canonicalTwistIsometry` and `canonicalTwistIsometry_rightAction` to \(\theta\) with the four Library lemmas listed above. The algebra \(A\) is nontrivial because its dimension \(n^2\) over \(F\) is positive, and the right invariance of the norm-one Haar measure is `normOneHaarRightInvariant` for the connected reductive group \(G_d\).

For the trace, the quotient \([G_d]\) is compact by the second clause of `divisionAlgebraUnitsCompactQuotient`, which applies because \(A\) is a central division algebra over \(F\). The first clause of `divisionCanonicalTwistedTraceExpansion` shows that \(T_f\) is trace class for smooth compactly supported \(f\). The theorem `canonicalTwistedIntegratedAction_hasSum_isotypic` then gives the statement, since \(T_f\) is by definition the operator `canonicalTwistedIntegratedAction` for \(\theta\).

## Source

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de GL(n)*, Publications mathématiques de l'IHÉS 73 (1991), registered as `clozel-1991-selfdual-galois`. Clozel's totally real field \(F\) and CM field \(F_c\) are the fields \(E\) and \(F\) here, and his division algebra \(D\) over \(F_c\) is \(A\). In §4.3, printed p. 122, \(R\) is the representation of \(U(\mathbb A_c)=\tilde U(\mathbb A)\), for \(\tilde U=\operatorname{Res}_{F_c/F}D^\times\), on \(L^2(U(F_c)\backslash U(\mathbb A_c))\), and \(I_\theta\) is the operator given by the conjugation \(\theta\) defined by the unitary form. Formula (4.6) writes \(\operatorname{trace}(R(\varphi)I_\theta)\) as a sum over the representations fixed by \(\theta\). In §4.4, (4.18), printed p. 129, the same trace is the sum of \(\operatorname{trace}(\eta(\varphi)I_\theta)\) over the \(\theta\)-fixed \(\eta\) occurring in \(R\). This module proves that expansion for the canonical quotient \(A_{G_d}\,G_d(F)\backslash G_d(\mathbb A_F)\), with \(G_d(\mathbb A_F)=A^\times(\mathbb A_F)=\tilde U(\mathbb A_E)\), and with the Haar measure of the Library in place of Clozel's Tamagawa normalization of §4.2. It groups each \(\eta\) with its multiplicity into one isotypic component and compresses the full twisted operator to each fixed component, so it does not use the strong multiplicity one theorem for \(D^\times\) invoked on p. 130. It does not treat the projection of \(I_\theta\) to the spherical vectors \(\eta^{K^S}\simeq\eta_S\) that forms \(I_{\theta,S}\) on p. 130 after (4.19).
