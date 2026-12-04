# Proof of the irreducibility criterion of Kaplan, Lapid and Zou, Corollary 5.5

This module proves `KPProductIrreducibilityCriterionStatement` (module
`Langlands.Covering.KazhdanPatterson.KPIrreducibilityCriterionStatement`)
as the theorem `kpProductIrreducibilityCriterion`. This is Kaplan, Lapid and
Zou, *Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, Represent.
Theory 27 (2023), Corollary 5.5, p. 1070 (PDF p. 30), for the
Kazhdan–Patterson covers \(G_s\) of \(\mathrm{GL}_s(F)\) with parameter
\(c\). Let \(\sigma_1,\dots,\sigma_k\) be irreducible genuine
representations of the covers of the blocks of a block shape \(B\), let
\(\tau\) be a metaplectic tensor product of \((\sigma_1,\dots,\sigma_k)\) on
\(B\) and \(\tau'\) one of \((\sigma_k,\dots,\sigma_1)\) on the reversed shape,
both with central character \(\omega\). Let \(\pi\) be a nonzero genuine
representation of finite length of \(G_r\). If \(\pi\) is a subrepresentation
of \((\sigma_1\times\cdots\times\sigma_k)_\omega=i_B(\tau)\) and a quotient of
\((\sigma_k\times\cdots\times\sigma_1)_\omega=i_{B^{\mathrm{rev}}}(\tau')\),
and \(\tau\) occurs with multiplicity one in the Jordan–Hölder series of
\(r_B(i_B(\tau))\), then \(\pi\) is irreducible.

The source derives the corollary from Lemma 5.4 and the isomorphism (5.2),
Proposition 5.2(3), p. 1069:
\((\sigma_k\times\cdots\times\sigma_1)_\omega\simeq
\bar i_B((\sigma_1\otimes\cdots\otimes\sigma_k)_\omega)\). The source obtains
it from the conjugation of metaplectic tensor products by the longest Weyl
element (Proposition 4.13) and from \(P_B^-=w_0P_{B^{\mathrm{rev}}}w_0^{-1}\).
The Lean proof follows this route: it proves the conjugation statement it
needs for metaplectic tensor products, obtains (5.2), and applies
`kpIrreducibilityCriterion` (module
`Langlands.Covering.KazhdanPatterson.KPIrreducibilityCriterionProof`), the
proof of Lemma 5.4 for the composition \((r)\).

Throughout, \(g\) is an element of the cover whose projection is the block
reversal matrix `B.reverseMatrix F`. Conjugation \(x\mapsto g^{-1}xg\) maps
the covered Levi `leviPreimage B σ` onto `leviPreimage B.reverse σ`.

## Block reversal on the determinant-power subgroups

- `reindexGroup_symm_mulSingle`: reindexing a product of groups backwards
  along an equivalence of index types sends the tuple supported at \(j\) to
  the tuple supported at the image of \(j\).
- `reverseMatrix_conj_leviBlockInclusion`: in \(\mathrm{GL}_r(F)\),
  conjugation by the reversal matrix carries the \(j\)-th block of the
  reversed shape onto block \(k+1-j\) of the original shape (indices from
  \(1\)). It is the Library identity `reverseMatrix_mul_leviEmbedding` after
  identifying the two block inclusions under `leviReverseEquiv`.
- `coveredLeviBlockInclusion_inl`: the inclusion of a block cover into the
  covered Levi is the identity on the coefficients.
- `reverseLift_conj_coveredLeviBlockInclusion`: on the determinant-power
  preimage of each block, \(x\mapsto g^{-1}xg\) composed with the inclusion of
  block \(k+1-j\) of the original shape equals the inclusion of block \(j\) of
  the reversed shape (for the same block cover). The two homomorphisms from
  the block cover agree after projection to \(\mathrm{GL}_r(F)\) by the
  previous identity, and agree on coefficients because these are central.
  The Library theorem `coverHom_eq_on_determinantPowerPreimage` then makes
  them agree on the determinant-power preimage. It needs \(e\neq0\) in \(F\)
  and coefficients of exponent \(e\).
- `reverseLift_conj_powerProjection`: the same holds for the product
  presentations of the determinant-power subgroups of the two covered Levis
  (`localAmbientPowerPresentation`, `coveredLeviPowerEquiv`). Conjugating the
  image of a reindexed tuple of block elements of the original shape gives
  the image of the tuple for the reversed shape. Both sides are
  homomorphisms on the product of the blocks. By `MonoidHom.pi_ext` it
  suffices to compare them on tuples supported at one index, which
  `coveredLeviPowerEquiv_projection_mulSingle` and the previous lemma do.

## Conjugating a metaplectic tensor product

`conjugationEquiv_comp_leviPreimageCoefficientInclusion`: conjugation by \(g\)
is the identity on the central coefficients. So pullback along the
topological isomorphism `conjugationEquiv g` from `leviPreimage B σ` to
`leviPreimage B.reverse σ` (`GenuineSmoothRep.pullbackFunctor`) maps genuine
representations of the reversed covered Levi to genuine representations of
the original one. On the underlying smooth representations this is the
conjugation functor \(\tau'\mapsto{}^g\tau'\) of
`Aubert.General.conjugationFunctor`.

`isGenuineMetaplecticTensorProduct_reverseConjugate`: if \(\tau'\) satisfies
`IsGenuineMetaplecticTensorProduct` on the reversed shape for the family
\(j\mapsto\pi_{k+1-j}\) and the central character \(\omega\), then
\({}^g\tau'\) satisfies it on the original shape for \((\pi_1,\dots,\pi_k)\)
and the same \(\omega\). The three conditions:

- Irreducibility is preserved by composing with a group isomorphism
  (`CuspidalSupport.isIrreducible_comp_mulEquiv_iff`).
- The centre of the cover commutes with \(g\), so it acts on \({}^g\tau'\) as
  on \(\tau'\), through \(\omega\).
- Let \(f'\) be a nonzero intertwiner from the tensor product of the
  restricted blocks of the reversed family into the restriction of \(\tau'\)
  to its determinant-power subgroup, nonzero at \(z'\). Compose it with the
  reindexing isomorphism of tensor products `FiniteTensor.reindexEquiv` along
  `Fin.revPerm`, which takes \(\bigotimes_i V_i\) to
  \(\bigotimes_j V_{k+1-j}\). Every element of the determinant-power subgroup
  of the original covered Levi is the image of a reindexed tuple of block
  elements. On such an element the tensor product acts by the external
  tensor action (`coveredLeviPowerTensor_projection`), and reindexing
  intertwines the two external actions (`FiniteTensor.reindexEquiv_apply_action`).
  Its conjugate by \(g\) is the image of the tuple for the reversed shape
  (`reverseLift_conj_powerProjection`). So the composite intertwines the
  tensor product for the original shape with the restriction of
  \({}^g\tau'\). It is nonzero at the preimage of \(z'\).

## The corollary

`kpProductIrreducibilityCriterion` fixes the topology of \(G_r\) given by the
local splitting and a lift \(g\) of the block reversal matrix.

1. By the previous section \({}^g\tau'\) is a metaplectic tensor product of
   \((\sigma_1,\dots,\sigma_k)\) on \(B\) with central character \(\omega\).
2. `kpMetaplecticTensorProduct` (module
   `Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductProof`)
   gives uniqueness of metaplectic tensor products for the cocycle
   `steinbergKPCocycle` with parameter \(c\). That cocycle equals the cover
   \(G_r\) of the statement, the cocycle with parameter \(0\) times the
   determinant twist by \(c\). The equality is checked pointwise from the
   definitions, as in `KPProductIrreducibilityIndependence`, and transports
   the uniqueness predicate to \(G_r\). Hence \(\tau\simeq{}^g\tau'\) as
   genuine representations.
3. The radicals of the standard parabolic of the reversed shape and of the
   opposite parabolic of \(B\) are limits of compact subgroups
   (`kpParabolic_radical_isLimitOfCompactSubgroups`,
   `kpOppositeParabolic_radical_isLimitOfCompactSubgroups`), so their moduli
   are unimodular. With trivial radical character, `normalizedInductionIso`
   identifies `kpNormalizedInduction` for the reversed shape and
   `kpOppositeNormalizedInduction` for \(B\) with the normalized parabolic
   inductions of the two semidirect decompositions. Conjugation by \(g\)
   carries the opposite parabolic of \(B\), its Levi and its radical onto
   the reversed standard parabolic, its Levi and its radical
   (`kpReverse_conj_mem_oppositeParabolic_iff`, `kpReverseLevi_mem_iff`,
   `kpRadical_reversal_conjugation`). `inductionConjugationIsoApp` then
   gives \(i_{B^{\mathrm{rev}}}(\tau')\simeq\bar i_B({}^g\tau')\), and with
   step 2 \(i_{B^{\mathrm{rev}}}(\tau')\simeq\bar i_B(\tau)\). This is (5.2).
   The isomorphism is assembled as in
   `kpNormalizedJacquet_detects_reversedInduction_image` (module
   `Langlands.Covering.KazhdanPatterson.KPReversedInductionQuotient`).
4. Composing the given surjection \(i_{B^{\mathrm{rev}}}(\tau')\to\pi\) with
   the inverse of this isomorphism makes \(\pi\) a quotient of
   \(\bar i_B(\tau)\). Lemma 5.4 (`kpIrreducibilityCriterion`) applies to
   \(\tau\), which is irreducible as a metaplectic tensor product, and to
   \(\pi\), with the given injection into \(i_B(\tau)\) and the given
   multiplicity hypothesis. So \(\pi\) is irreducible.

## Sources

- E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible
  representations of metaplectic covers of the general linear group over a
  non-archimedean local field*, Represent. Theory 27 (2023), pp. 1041–1087:
  Proposition 5.2(3), relation (5.2), and its proof, p. 1069 (PDF p. 29);
  Lemma 5.4 and Corollary 5.5, p. 1070 (PDF p. 30).
  [DOI 10.1090/ert/659](https://doi.org/10.1090/ert/659)
