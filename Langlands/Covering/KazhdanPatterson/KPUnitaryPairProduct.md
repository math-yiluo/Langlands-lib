# Irreducibility of a semisimple product with a word of multiplicity one

## Main result

`kpPairProduct_isIrreducible_of_semisimple`: let \(P\) be a product of \((x,y)\) as in
`kpPairProduct_words` (module `KPPairProductWords`), with letters \(\lambda_i\) on which the lifted
\(n\)-th power of \(a\) acts by the scalars \(z_\lambda(i)\). If the representation underlying \(P\)
is semisimple and at most one pair shuffle \(e\) satisfies \(z_\lambda\circ e=z_\lambda\), then \(P\)
is irreducible.

## Proof

\(P\) is nonzero and has an irreducible subrepresentation \(T_1\); by semisimplicity \(T_1\) has a
complement. If the complement is nonzero it contains an irreducible subrepresentation \(T_2\) with
\(T_1\cap T_2=0\). By `kpPairProduct_words` both \(T_1\) and \(T_2\) carry a composition factor with
block scalars \(z_\lambda\) in their uniform Jacquet modules; the Jacquet functor is exact
(`kpLeviJacquet_isExact`), so the uniform Jacquet module of \(P\) contains that word at least twice,
while the count of `kpPairProduct_words` bounds it by the number of shuffles fixing \(z_\lambda\),
which is at most one. Hence the complement is zero and \(P=T_1\).

This is the multiplicity-one argument for unitary (hence semisimple) inductions used in Lapid and
Mínguez, Lemma A.4 (p. 47 of the preprint): a unitary product in which the inducing word occurs with
multiplicity one in the Jacquet module is irreducible. Kaplan, Lapid and Zou, in the paragraph after
Proposition 7.4 (p. 1083), refer to Lapid and Mínguez, Appendix A, for the unlinked cases.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), Proposition 7.4 and the paragraph after it (p. 1083).
- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.4 (p. 47 of the preprint).
