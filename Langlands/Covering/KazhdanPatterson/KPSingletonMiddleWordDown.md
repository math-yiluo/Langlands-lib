# No irreducible representation has the single uniform Jacquet word \(\rho,\rho\nu_\rho^{-1},\rho\)

Throughout, \(\rho\) is an irreducible quasicuspidal genuine representation of rank \(d\) of the
Kazhdan–Patterson cover whose central character has norm \(|\det|^{-s}\), \(s_0>0\) is a reducibility
point of \(\rho\) (some product of \(\rho\) and \(\rho\nu^{s_0}\) is reducible), and \(\rho\nu^x\)
denotes the twist `kpLineTwist x ρ`. Write \(c=\rho\nu^{s+s_0}\), \(b=\rho\nu^{s}\) and
\(a=\rho\nu^{s-s_0}\); when \(b\) is unitarizable the line \((c,b,a)\) is centered.

## Result

`kpLine_false_of_middle_word_down`: if \(b=\rho\nu^s\) is unitarizable, no irreducible genuine
representation \(T\) of rank \(3d\) has uniform Jacquet module a metaplectic tensor product of
\((b,a,b)=(\rho\nu^s,\rho\nu^{s-s_0},\rho\nu^s)\).

This is the mirror image of `kpLine_false_of_middle_word` (module `KPSingletonMiddleWord`), with
\(\nu_\rho\) replaced by \(\nu_\rho^{-1}\). Like it, it is an auxiliary claim of this formal proof and
is not stated in the sources: it is the input of `kpLine_middle_isIrreducible` (module
`KPSingletonMiddleProduct`), the case \([-1,1]\times[0]\) of Lapid and Mínguez, Lemma A.7.

## Proof

Suppose \(T\) exists. By `kpPair_decomposition`, \(T\) embeds in a product \(x\times b\) with \(x\) of
uniform Jacquet word \(b\,a\); by `exists_kpLine_descending_socle_left`, \(c\times x\) contains the
unitarizable socle \(\pi\) of the descending line \((c,b,a)\). In a product \(Q\) of \((c,x,b)\) the
word \(c\,b\,a\,b\) occurs at most once; \(Q\) contains a product \(P\) of \((c,T)\) and a product \(Y\)
of \((\pi,b)\), irreducible by `kpLine_unitary_pair_isIrreducible_left`. If \(Y\subseteq P\), then
\(Y\) is isomorphic to a product of \((b,\pi)\) (`kpIrreducibleProductCommutationFor`), giving \(P\) the word \(b\,c\,b\,a\), which no shuffle of
\((c,\;b\,a\,b)\) carries; otherwise \(Y\) embeds in \(Q/P\), and \(P\) and \(Q/P\) both carry the word
\(c\,b\,a\,b\), a contradiction.

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. The case \([-1,1]\times[0]\) in the proof of Lemma A.7 (p. 50 of the preprint).
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), the paragraph after Proposition 7.4 (p. 1083).
