# Weak classes of the factors of a conjugated metaplectic tensor product

Let \(F\) be a nonarchimedean local field and \(n\) an integer that is nonzero in \(F\). Fix the
family of covers \(\mathcal G_s\) = `(K s).pointwiseMul (determinantTwist H c)` of
\(\mathrm{GL}_s(F)\), with local split data `D s`, and a faithful character \(\varepsilon\) of the
\(n\)-th roots of unity.

Let \(C\) and \(C'\) be block shapes of \(r\), and let \(w\) be a permutation of the coordinates
whose permutation matrix \(P_w\) conjugates the Levi subgroup of \(C\) onto that of \(C'\)
(`CuspidalSupport.ConjugatesLevi C C' w`). Then \(w\) carries block \(k\) of \(C\) onto block
\(k' = \) `CuspidalSupport.blockMap C C' w k` of \(C'\). The module proves that conjugation by a
lift of \(P_w\) to the cover permutes the factors of a metaplectic tensor product along this block
map, up to weak equivalence. This is the covering analogue of the elementary fact that
\(P_w (\pi_1 \otimes \cdots \otimes \pi_k) P_w^{-1}\) is the tensor product of the permuted
factors; for metaplectic tensor products the factors are only determined up to weak
equivalence (Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic
covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
(2023), §4.2, pp. 1066–1067, the paragraph on permutations of the blocks immediately before
Proposition 4.13, and Proposition 4.13; Mezo, *Metaplectic tensor products for irreducible
representations*, Pacific J. Math. 215 (2004)). In that paragraph the conjugate by the
permutation matrix of the embedding of a block and the embedding of the permuted block have the
same projection, so they differ by a twist by a character of \(F^\times\) of order dividing
\(n\) composed with the determinant, and hence agree on the determinant-power subgroup
\(H_{r_i}\) of the block. Proposition 4.13 deduces that the metaplectic tensor product commutes
with the permutation of the blocks. The Lean proof establishes the corresponding agreement on
the determinant-power preimage after reindexing and inner conjugation, by comparing the
projections and the coefficient inclusions. The Library records the weak equivalence class of a
member \(\alpha\) of the family by `kpWeakClassOf`.

## Generic lemmas (namespace `WeylFactorClasses`)

- `nonzero_map_of_spanning_ranges`: if \(X\) is a semisimple module whose module maps to \(Y\)
  have ranges spanning \(Y\), a nonzero module map \(X' \to Y\) gives a nonzero module map
  \(X' \to X\) (lift through the direct sum of copies of \(X\), which is semisimple).
- `nonzero_restrictionIntertwiner_of_conjugation`: let \(N\) be a normal subgroup of finite index
  of \(G\) and \(j : G \to M\) a homomorphism such that conjugation by every element of \(M\)
  acts on \(j(N)\) as conjugation by an element of \(G\). If \(\rho\) and \(\tau\) are
  irreducible and both \(\rho\) and \(\rho'\) have nonzero \(N\)-intertwiners into \(\tau\) read
  through \(j\), then \(\rho'\) has a nonzero \(N\)-intertwiner into \(\rho\). The proof shows
  that the ranges of the \(N\)-maps \(\rho \to \tau\) span \(\tau\) (their sum is \(M\)-stable by
  the conjugation hypothesis, hence everything by irreducibility of \(\tau\)) and that
  \(\rho|_N\) is semisimple (Clifford theory for a finite-index normal subgroup), and applies the
  previous lemma.

## Linear lemmas

- `permutation_inv_conj_leviBlockInclusion`: \(P_w^{-1}\, \iota'_{k'}(x)\, P_w =
  \iota_k(\) `factorHom hw k x` \()\), where \(\iota_k\) and \(\iota'_{k'}\) are the block
  inclusions into the Levi subgroups of \(C\) and \(C'\). It follows from
  `leviConjugation_symm_embedding` and `leviConjugation_symm_mulSingle_ne`.
- `size_blockMap`: block \(k\) of \(C\) and block \(k'\) of \(C'\) have the same size.
- `blockSelfPerm` and `factorHom_reindex`: after the size of block \(k'\) is identified with the
  size of block \(k\) (`GeneralLinear.reindex (finCongr h)`), `factorHom hw k` is conjugation
  by the permutation matrix of a permutation of the block coordinates, by an entrywise
  computation (`factorHom_apply_entry`, `GeneralLinear.permutation_conjugate_entry`).

## Covers of equal rank

- `kpCoverCongr`: for \(s = s'\), the identification of \(\mathcal G_s\) with
  \(\mathcal G_{s'}\); `kpCoverCongr_refl`, `projection_kpCoverCongr` (over the reindexing of
  matrices) and `kpCoverCongr_inl` (identity on coefficients).
- `kpWeakClassOf_eq_of_blockIntertwiners`: let \(\alpha\) and \(\beta\) be irreducible genuine
  representations of \(\mathcal G_s\) and \(\mathcal G_{s'}\) with \(s = s'\) and \(s > 0\), and
  \(\tau\) an irreducible representation of a group \(M\). Suppose \(j\) and \(j'\) are
  homomorphisms from the covers to \(M\), conjugation by \(M\) acts on \(j\) of the
  determinant-power preimage \(N\) through conjugation in \(\mathcal G_s\), and
  \(j'(\text{kpCoverCongr}(y)) = j(b y b^{-1})\) for \(y \in N\) and a fixed \(b\). If
  \(\alpha|_N\) and \(\beta|_{N'}\) have nonzero intertwiners into \(\tau\) read through \(j\) and
  \(j'\), then \(\alpha\) and \(\beta\) have the same weak class. Proof: after identifying
  \(s'\) with \(s\), the second intertwiner is an \(N\)-intertwiner from the conjugate
  \(\beta \circ \mathrm{Ad}(b^{-1})\) (again irreducible) into \(\tau \circ j\); the generic lemma
  gives a nonzero \(N\)-map \(t\) from it to \(\alpha\), and \(t \circ \beta(b^{-1})\) is a nonzero
  \(N\)-map \(\beta|_N \to \alpha|_N\). The Library's
  `isKPWeaklyEquivalent_of_powerRestrictionIntertwining` turns it into a weak equivalence.

## Main result

`kpWeakClassOf_eq_of_conjugate`: let \(X = (\alpha_1 \otimes \cdots)_\omega\) and
\(X' = (\beta_1 \otimes \cdots)_{\omega'}\) be metaplectic tensor products
(`IsGenuineMetaplecticTensorProduct`) on the covered Levi subgroups of \(C\) and \(C'\), with
irreducible factors. Let \(g\) be an element of the cover of \(\mathrm{GL}_r(F)\) with projection
\(P_w\) such that \(x \mapsto g^{-1} x g\) maps the covered Levi of \(C'\) onto the covered Levi
of \(C\), and suppose the conjugate \({}^g X\) (`Aubert.General.conjugationFunctor g hg`) is
isomorphic to \(X'\). Then for every block \(k\) of \(C\),
\[ \text{kpWeakClassOf}(\alpha_k) = \text{kpWeakClassOf}(\beta_{\text{blockMap}(k)}). \]

Proof. Take \(\tau = X\) on the covered Levi of \(C\), \(j\) the block inclusion of
\(\mathcal G_{s}\) for block \(k\), and \(j'\) the block inclusion for block \(k'\) of \(C'\)
followed by conjugation by \(g^{-1}\). `IsGenuineMetaplecticTensorProduct.exists_blockIntertwiner`
gives a nonzero intertwiner from \(\alpha_k\) restricted to the determinant-power preimage into
\(X\) read through \(j\), and one from \(\beta_{k'}\) into \(X'\), which the inverse of the given
isomorphism turns into one into \(X\) read through \(j'\). The conjugation hypothesis on \(j\)
is `exists_conjugate_coveredLeviBlockInclusion`. Let \(b\) lift the permutation matrix of
`factorHom_reindex`. The two homomorphisms \(y \mapsto j'(\text{kpCoverCongr}(y))\) and
\(y \mapsto j(b y b^{-1})\) have the same projection by the linear lemmas, and agree on
coefficients, which are central (`coe_coveredLeviBlockInclusion_inl`,
`CentralTwoCocycle.inl_mem_center`); by `coverHom_eq_on_determinantPowerPreimage` they agree on
the determinant-power preimage. `kpWeakClassOf_eq_of_blockIntertwiners` concludes.
