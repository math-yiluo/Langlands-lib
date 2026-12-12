# Operators on fixed vectors that commute with the normalized self-intertwiners

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformFixedVectorFourierImage`
and does not prove it.

## Statement

Let `M` be a `RationalBorelModel` with a `RationalRootModel` for `R`, let \(\chi\) be a unitary
unramified character with stabilizer \(W_\chi\) in the Weyl group, and let
\(A : W \to \operatorname{End}_G I(\chi)\) be a family such that \(A(w)\) is normalized along
every admissible deformation (`IsUniformlyNormalizedSelfIntertwiner`, see
[UnramifiedUniformNormalization](UnramifiedUniformNormalization.md)) for each
\(w\in W_\chi\). Let \(H\) be an open subgroup of \(G\) contained in the level \(K\), and write
\(F=I(\chi)^H\) for the vectors fixed by \(H\) (`Langlands.fixedVectors`). If a
\(\mathbb C\)-linear map \(L : I(\chi)\to I(\chi)\) maps \(F\) into \(F\) and satisfies
\(L(A(w)v)=A(w)(Lv)\) for all \(w\in W_\chi\) and \(v\in F\), then there is an element
\(c\) of the group algebra \(\mathbb C[G]\) (`MonoidAlgebra ℂ G`) whose action
(`Representation.asAlgebraHom`) agrees with \(L\) on \(F\).

Since each \(A(w)\) commutes with \(G\), it maps \(F\) into \(F\), so the hypothesis says that
\(L|_F\) commutes with the operators \(A(w)|_F\). The conclusion is equivalent to the
Hecke-algebra form: \(L|_F\) is the action of an element of the Hecke algebra
\(\mathcal H(G/\!/H)\). Indeed, a bi-\(H\)-invariant locally constant function of compact
support is a finite combination of indicator functions of cosets \(gH\), and on \(H\)-fixed
vectors the indicator of \(gH\) acts as \(\operatorname{vol}(H)\,\pi(g)\); conversely
\(e_H\,\pi(c)\,e_H\) lies in \(\mathcal H(G/\!/H)\) and agrees with \(\pi(c)\) on \(F\) when
\(\pi(c)\) maps \(F\) into \(F\).

## Source

This is the surjectivity of Harish-Chandra's Fourier transform at one point of the unitary
unramified principal series, read on the vectors fixed by an open compact subgroup.

- Silberger, *Introduction to harmonic analysis on reductive p-adic groups*, Princeton
  University Press, 1979, §5.5.3, printed pp. 346–350. Lemma 5.5.3.4 (p. 348): for a unitary
  discrete series \(\omega_0\) of the Levi subgroup, the map \(\alpha\mapsto\alpha_0^P\) from
  the Schwartz algebra \(\mathcal C(G)\) to \(L(\omega_0,0,P)\), the operators that are
  invariant under the normalized intertwining operators \({}^0c(s)\), \(s\in W(\omega_0)\), is
  surjective, and \(\alpha_0^P\) is given by the action \(\pi_{\omega_0}(\alpha')\).
  Theorem 5.5.3.2 (p. 347) deduces that for small open compact \(K_0\) the algebra
  \(\Gamma_{K_0}\) is the commuting algebra of the induced representation. Here the Levi
  subgroup is the torus and \(\omega_0=\chi\).
- Waldspurger, *La formule de Plancherel pour les groupes p-adiques, d'après Harish-Chandra*,
  J. Inst. Math. Jussieu 2 (2003), Théorème VIII.1.1, p. 320: the wave-packet map \(\kappa\) is
  surjective, equivalently every Schwartz function is the wave packet of its Fourier
  transform, which is a \(W\)-invariant section.

The sources state the result for the Schwartz algebra. The form above follows because the
operators on the finite-dimensional space \(F\) given by bi-\(H\)-invariant functions form a
finite-dimensional, hence closed, space, and the compactly supported functions are dense in
the Schwartz algebra. The operators \(A(w)\) differ from the operators \({}^0c(s)\) of the
sources by nonzero scalars, so commuting with one family is the same as commuting with the
other.
