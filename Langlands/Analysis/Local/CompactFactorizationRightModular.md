# Right translation of modular functions over a compact factor

Let \(G\) and \(P\) be second countable, locally compact Hausdorff groups
with their Borel σ-algebras, let \(\iota : P\to G\) be a continuous
homomorphism that is a closed embedding, and let \(K\le G\) be a compact
subgroup with \(G=\iota(P)K\), meaning that every \(g\in G\) can be written
as \(g=\iota(q)k\) with \(q\in P\), \(k\in K\). No product decomposition
\(P\times K\cong G\) is assumed, and \(\iota(P)\cap K\) may be a nontrivial
compact group. Write \(\Delta_P\) for Mathlib's modular character
`Measure.modularCharacter` of \(P\).

## Main result

`CompactFactorization.lintegral_compact_mul_right_of_modular_hom`: assume in
addition that \(G\) carries a left Haar measure \(\mu\) that is also right
invariant. Let \(\nu\) be a Haar measure on \(K\), and let
\(\varphi : G\to[0,\infty]\) be measurable with
\[
  \varphi(\iota(q)g)=\Delta_P(q)\,\varphi(g)\qquad(q\in P,\ g\in G).
\]
Then for every \(g\in G\)
\[
  \int_K \varphi(kg)\,d\nu(k)=\int_K\varphi(k)\,d\nu(k).
\]

This generalizes the right translation formula of
`CompactFactorizationRightTranslationStatement`, proved in the module
`Langlands.Analysis.CompactFactorizationRightTranslation`, which assumes that
the multiplication map \(P\times K\to G\) is a homeomorphism. The present
form applies to a parabolic subgroup \(MAN\) of a real reductive group and
its maximal compact subgroup \(K\), where \(MAN\cap K=M\cap K\) is in general
nontrivial. This is the integral identity behind the unitarity of
normalized induction in Knapp, *Representation Theory of Semisimple Groups*
(1986), §VII.2, printed pp. 169–170.

## Proof

`CompactFactorization.exists_slice_of_modular` first produces a measurable
\(f\ge 0\) on \(G\) with
\[
  \int_P f(\iota(q)g)\,d\mu_P(q)=\varphi(g)\qquad(g\in G)
\]
for a Haar measure \(\mu_P\) on \(P\). Choose a compact neighbourhood \(W\)
of \(1\) in \(G\) and put \(B=WK\), which is compact. The function
\(b(g)=\mu_P\{q : \iota(q)g\in B\}\) is measurable, finite because \(\iota\)
is a closed embedding and \(B\) is compact, and positive because
\(G=\iota(P)K\): for \(g=\iota(q_0)k_0\), the set
\(\{q:\iota(qq_0)\in W\}\) is a neighbourhood of \(q_0^{-1}\) contained in the
set defining \(b(g)\). Right translation in \(P\) multiplies \(\mu_P\) by
\(\Delta_P\) (Mathlib's `map_right_mul_eq_modularCharacterFun_smul`), so
\(b(\iota(q)g)=\Delta_P(q)\,b(g)\). Then
\(f=1_B\,\varphi\,b^{-1}\) works: the factor \(\varphi\,b^{-1}\) is constant
along left \(\iota(P)\)-orbits, and the orbit integral of \(1_B\) is \(b\).

For the main result, the lemma `exists_pos_eq_smul_map_hom_mul_prod` of
`Langlands.Analysis.Local.CompactFactorizationModularComparison` gives
\(c>0\) with \(\mu=c\cdot m_*(\mu_P\times\nu)\), where
\(m(q,k)=\iota(q)k\). Hence, for every measurable \(h\ge 0\),
\[
  \int_G h\,d\mu=c\int_K\int_P h(\iota(q)k)\,d\mu_P(q)\,d\nu(k).
\]
Apply this to \(h=f\) and to \(h=f(\,\cdot\,g)\). By the slice property the
inner integrals are \(\varphi(k)\) and \(\varphi(kg)\). The left sides agree
by right invariance of \(\mu\). Cancelling the finite positive constant \(c\)
gives the formula.
