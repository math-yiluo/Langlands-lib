# A product \(x\times y\) whose uniform Jacquet words are \(b\,c\,b'\) and \(b\,b'\,c\)

The module treats a product of irreducible genuine representations \(x\) of rank \(2d\) and \(y\) of
rank \(d\) whose normalized uniform Jacquet modules are metaplectic tensor products of
\((\lambda_0,\lambda_1)\) and of \((\lambda_2)\), for irreducible quasicuspidal letters \(\lambda_i\) of
rank \(d\), where \(\lambda_2\) has the same block scalar as \(\lambda_0\). Products are taken in the
sense of `IsKPInducedProduct`, whose inducing tensor is irreducible.

## Main results

- `kp_false_of_single_word_irreducible_pair`: let \(\lambda'_0,\lambda'_1,\lambda'_2\) be irreducible
  quasicuspidal letters of rank \(d\) such that every product (`IsKPInducedProduct`) of
  \((\lambda'_0,\lambda'_1)\) is irreducible. Then no irreducible genuine \(C\) of rank \(3d\) has
  uniform Jacquet module a metaplectic tensor product of \(\lambda'_0,\lambda'_1,\lambda'_2\).
  Indeed, by `kpPair_decomposition`, \(C\) embeds in a product \(x\times y\) with \(x\) of rank \(2d\)
  having Jacquet module \(\lambda'_0\otimes\lambda'_1\); then \(x\) embeds in a product of
  \((\lambda'_0,\lambda'_1)\), which is irreducible, so \(x\) is that product and its uniform Jacquet
  module has length two (`kpUniformPair_jacquet_length`), contradicting the single word.
- `kpSingletonFirst_isIrreducible`: let \(x\) and \(y\) be irreducible genuine representations of
  ranks \(2d\) and \(d\), and \(\lambda_0,\lambda_1,\lambda_2\) irreducible quasicuspidal letters of
  rank \(d\), such that the normalized uniform Jacquet modules of \(x\) and \(y\) are metaplectic tensor
  products of \((\lambda_0,\lambda_1)\) and \((\lambda_2)\), with block scalars
  \(z_\lambda(2)=z_\lambda(0)\ne z_\lambda(1)\). Assume that every product of two letters among
  \(\lambda_0,\lambda_2\) is irreducible, and let \(P\) be a product of \((x,y)\)
  (`IsKPInducedProduct`) no irreducible subrepresentation of which has uniform Jacquet module a
  metaplectic tensor product of \(\lambda_0,\lambda_1,\lambda_2\). Then \(P\) is irreducible.

The irreducibility of \(x\) and \(y\) is needed: the word count below comes from `kpPairProduct_words`,
which uses it. For the linear group, let \(x=Z([0,1]_1)\oplus\sigma\) with \(\sigma\) a supercuspidal
representation of \(\mathrm{GL}_2\) with the same central character as \(Z([0,1]_1)\), and \(y=1\).
The uniform Jacquet module of \(x\) is still \(1\otimes\nu\), but the ordinary induction
\(x\times y=(Z([0,1]_1)\times1)\oplus(\sigma\times1)\) is reducible, both summands being nonzero, while
no irreducible subrepresentation has the single word \((1,\nu,1)\) (Bernstein and Zelevinsky, §2.12).

## Proof of `kpSingletonFirst_isIrreducible`

By `kpPairProduct_words`, the uniform Jacquet module of \(P\) is counted by the three shuffles of
the shape \((2,1)\), with words \(\lambda_0\lambda_1\lambda_2\), \(\lambda_0\lambda_2\lambda_1\) and
\(\lambda_2\lambda_0\lambda_1\). Writing \(b=z_\lambda(0)=z_\lambda(2)\) and \(c=z_\lambda(1)\), at most
one composition factor has block scalars \(z_\lambda=(b,c,b)\), at most two have block scalars
\((b,b,c)\), and none has other scalars.

Let \(T\) be an irreducible subrepresentation of \(P\); its uniform Jacquet module has a composition
factor with block scalars \(z_\lambda\). If that Jacquet module had length one, it would be the word
of the identity shuffle, a metaplectic tensor product of \(\lambda_0,\lambda_1,\lambda_2\), which the
hypothesis excludes; so it also has a composition factor with scalars \((b,b,c)\). If \(P\ne T\),
take an irreducible quotient \(C\) of \(P\) that is a subquotient of \(P/T\)
(`SmoothRep.exists_irreducible_quotient_subquotient_of_nonzero`). By exactness of the Jacquet functor
the uniform Jacquet module of \(P/T\) has no factor with scalars \(z_\lambda\) and at most one with
scalars \((b,b,c)\); since \(C\) has a nonzero uniform Jacquet module, it is irreducible
(`SmoothRep.ClassCount.isIrreducible_of_count_le_one`) and is a word \(W_e\) with \(e(2)=1\), a
metaplectic tensor product of \(\lambda_{e(0)},\lambda_{e(1)},\lambda_1\) with
\(\{e(0),e(1)\}=\{0,2\}\). The products of that first pair are irreducible, so
`kp_false_of_single_word_irreducible_pair` gives a contradiction. Hence \(P=T\).

In the Library this result serves the endpoint product \(Z([0,1]_\rho)\times\rho\) of Lapid and
Mínguez, Lemma A.6 (module `KPSingletonFirstLine`). The count of the \((2,1)\) shuffles and the
exclusion of the two single-word cases are components of this formal proof; the proof of Lemma A.6
in the source argues differently, through the contragredient and \(\rho\times L([0,1]_\rho)\).

## Sources

- E. Lapid and A. Mínguez, *On parabolic induction on inner forms of the general linear group over a non-archimedean local field*, Selecta Math. (N.S.) 22 (2016), 2347–2400, Appendix A. Lemma A.6 (pp. 48–49 of the preprint).
- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field*, Representation Theory 27 (2023), 1041–1087. [doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), the paragraph after Proposition 7.4 (p. 1083), and the geometric lemma, Proposition 5.7 (§5.5, p. 1071), behind the shuffle count.
- I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive p-adic groups. I*, Ann. Sci. ÉNS 10 (1977), §2.12 (geometric lemma), for the linear example.
