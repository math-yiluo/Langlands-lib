# The product \(Z(\rho\nu^x,\rho\nu^{x+s_0},\rho\nu^{x+2s_0})\times\rho\nu^{x+s_0}\) is irreducible

Let \(\rho\) be an irreducible quasicuspidal genuine representation of rank \(d\) of the
Kazhdan–Patterson cover with reducibility exponent \(s_0\), and write \(a=\rho\nu^x\),
\(b=\rho\nu^{x+s_0}\), \(c=\rho\nu^{x+2s_0}\); their block scalars are pairwise distinct
(`exists_kpLine_scalar_injective`).

## Results

- `kpLine_false_of_word_down`: no irreducible genuine representation of rank \(3d\) has uniform
  Jacquet module a metaplectic tensor product of \((b,a,b)\). A real twist centers the line, and
  `kpLine_false_of_middle_word_down` (module `KPSingletonMiddleWordDown`) applies.
- `kpLine_middle_sub_count`: let \(Z_1\) be irreducible of rank \(3d\) with uniform Jacquet word
  \(a\,b\,c\), and \(T\) an irreducible subrepresentation of a product \(P\) of \(Z_1\) and \(b\). Then the
  uniform Jacquet module of \(T\) has at least two composition factors with block scalars of
  \(a\,b\,b\,c\).
- `kpLine_middle_isIrreducible`: with \(Z_1\) as above and \(Z_2\) irreducible of rank \(d\) with uniform
  Jacquet word \(b\), every product of \((Z_1,Z_2)\) is irreducible.

This is the case \([-1,1]\times[0]\) of the proof of Lapid and Mínguez, Lemma A.7 (p. 50 of the
preprint), for the covers. There the socle of \(Z([-1,1]_\rho)\times\rho\) contains the word (A.2),
\(\rho\nu_\rho^{-1}\otimes\rho\otimes\rho\otimes\rho\nu_\rho\), that is \(a\,b\,b\,c\), with
multiplicity two by Lemma A.6 and Frobenius reciprocity; `kpLine_middle_sub_count` is this step. The
source concludes by the same count for the cosocle; the proof here instead excludes a remaining
irreducible quotient through the single word \(b\,a\,b\,c\), an auxiliary step of this formal proof.

## Proofs

`kpLine_middle_sub_count`: by `kpPair_decomposition`, \(Z_1\) embeds in a product \(a\times y\) with
\(y\) of uniform Jacquet word \(b\,c\). The product \(W=y\times b\) is irreducible by
`kpLine_first_isIrreducible`, and its uniform Jacquet module has length three (words \(b\,c\,b\),
\(b\,b\,c\), \(b\,b\,c\)). By associativity of products (`kpProductCalculus`), \(P\) lies in a product
\(Q\) of \((a,y,b)\), which is isomorphic to a product of \(a\) and \(W\). Applying
`kpPair_sub_jacquet_count_ge` (module `KPSingletonFrobeniusCount`) to \(T\subseteq a\times W\) with
\(L=3\) and the predicate "block scalars of \(a\,b\,b\,c\)": the only factor of \(a\times W\) with first
scalar \(a\) and other scalars is the word \(a\,b\,c\,b\), so \(T\) carries \(a\,b\,b\,c\) at least twice.

`kpLine_middle_isIrreducible`: replace \(Z_2\) by \(b\). By `kpPairProduct_words` the uniform Jacquet
module of \(P\) is bounded by the shuffles of \((3,1)\): one factor \(a\,b\,c\,b\), at most two
\(a\,b\,b\,c\), at most one \(b\,a\,b\,c\). An irreducible subrepresentation \(T\) carries \(a\,b\,c\,b\)
(the word of the identity) and \(a\,b\,b\,c\) twice (`kpLine_middle_sub_count`). If \(P\ne T\), an
irreducible quotient \(C\) of \(P\) that is a subquotient of \(P/T\) has nonzero uniform Jacquet module
with at most the single word \(b\,a\,b\,c\), so that module is irreducible and equal to that word. By
`kpPair_decomposition` for the shape \((3d,d)\), \(C\) embeds in a product \(x\times c\) with \(x\)
irreducible of uniform Jacquet word \(b\,a\,b\), which `kpLine_false_of_word_down` excludes. Hence
\(P=T\).

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. The case \([-1,1]\times[0]\) in the proof of Lemma A.7 (p. 50 of the preprint), the multiplicity-two argument for the word (A.2).
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), the paragraph after Proposition 7.4 (p. 1083).
