# No irreducible representation has the single uniform Jacquet word \(\rho,\rho\nu_\rho,\rho\)

Throughout, \(\rho\) is an irreducible quasicuspidal genuine representation of rank \(d\) of the
Kazhdan–Patterson cover whose central character has norm \(|\det|^{-s}\), \(s_0>0\) is a reducibility
point of \(\rho\) (some product of \(\rho\) and \(\rho\nu^{s_0}\) is reducible), and \(\rho\nu^x\)
denotes the twist `kpLineTwist x ρ`. Write \(c=\rho\nu^{s+s_0}\), \(b=\rho\nu^{s}\) and
\(a=\rho\nu^{s-s_0}\); when \(b\) is unitarizable the line \((c,b,a)\) is centered.

## Results

- `kpScalarWordClass_iff_of_hasKPScalarAt`: on an irreducible representation of the uniform covered
  Levi carrying the block scalars \(z\), the scalar word class of \(\mu\) holds exactly when \(z=\mu\).
- `kpLine_false_of_middle_word`: if \(b=\rho\nu^s\) is unitarizable, no irreducible genuine
  representation \(T\) of rank \(3d\) has uniform Jacquet module a metaplectic tensor product of
  \((b,c,b)=(\rho\nu^s,\rho\nu^{s+s_0},\rho\nu^s)\).

Here \(\nu_\rho=\nu^{s_0}\) is the reducibility point of \(\rho\). The exclusion of the word
\((b,c,b)\) is an auxiliary claim of this formal proof and is not stated in the sources: it is the
input of `kpLine_first_isIrreducible` (module `KPSingletonFirstLine`), the irreducibility of
\(Z([0,1]_\rho)\times\rho\) in Lapid and Mínguez, Lemma A.6. Kaplan, Lapid and Zou (p. 1083, the
paragraph after Proposition 7.4) refer to Lemma A.6 for the products of a segment of length two
with a one-member segment.

## Proof

Suppose \(T\) exists. By `kpPair_decomposition`, \(T\) embeds in a product \(b\times y\) with \(y\)
irreducible of rank \(2d\) and uniform Jacquet word \(c\,b\). By `exists_kpLine_descending_socle`,
\(y\times a\) contains the unitarizable socle \(\pi\) of the descending line \((c,b,a)\). Let \(Q\) be a
product of \((b,y,a)\); by associativity of products (`kpProductCalculus`, built from `kpProductAssociativity` and
`kpOneBlockProduct`), \(Q\) contains a product
\(P\) of \((T,a)\) and a product \(Y\) of \((b,\pi)\), and \(Y\) is irreducible by
`kpLine_unitary_pair_isIrreducible`. The word \(b\,c\,b\,a\) occurs at most once in the uniform
Jacquet module of \(Q\) (count of `kpTripleProduct_words`), the scalars of \(a,b,c\) being distinct.

- If \(Y\subseteq P\), then \(Y\) is also isomorphic to a product of \((\pi,b)\) (commutation of
  irreducible products, `kpIrreducibleProductCommutationFor`), so \(P\) has a composition factor with the word \(c\,b\,a\,b\); but no shuffle
  of \((b\,c\,b,\;a)\) produces that word (`kpPairProduct_words`).
- Otherwise \(Y\) embeds in \(Q/P\) and carries the word \(b\,c\,b\,a\), as does \(P\) (it contains
  \(T\otimes a\) as a word); so the word occurs twice in \(Q\), a contradiction.

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.6 (pp. 48–49 of the preprint).
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), the paragraph after Proposition 7.4 (p. 1083).
