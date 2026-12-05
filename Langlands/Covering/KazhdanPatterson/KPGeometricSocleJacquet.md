# The uniform Jacquet module of a socle, from geometric block scalars

The setting is the family of covers `G s = (K s) ⊗ determinantTwist H c` of
\(\mathrm{GL}_s(F)\), over a nonarchimedean local field \(F\), with coefficients
\(\mu_n(F)\), \(n\) nonzero in \(F\), and open local splittings `D s`. Fix \(m, d > 0\) and the
uniform block shape \(B_U\) of \(\mathrm{GL}_{md}\) with \(m\) blocks of size \(d\), with root
subset \(I_U\) (`BlockShape.leviRootSubsetEquiv`).

## Block scalars on the uniform Levi

- `uniformWord_blockScalarPower_action_of_family`: let \(\tau\) be a metaplectic tensor
  product of a family \(\lambda_0, \dots, \lambda_{m-1}\) on \(B_U\), and suppose the \(n\)-th
  power of a lifted scalar \(a \in F^\times\) acts on \(\lambda_j\) by a scalar \(z_j\). On the
  block-permutation word \(e\) (`kpUniformWord`) of the transport of \(\tau\) to the
  root-subset Levi, the lifted block scalar power of block \(i\)
  (`coveredLeviBlockScalarPower`, transported by `kpShapeLeviEquiv`) acts by \(z_{e(i)}\).
- `uniformBlockScalarStandard_mem_center`: that transported block scalar power is central in
  the root-subset Levi of \(I_U\).
- `uniformBlockScalarStandard_commute`: if block \(i\) is neither \(k\) nor \(k + 1\), the
  transported block scalar power of block \(i\) commutes with the Levi of the adjacent merge of
  blocks \(k, k + 1\) (`coveredLeviBlockScalarPower_commute_adjacentMerge`).

## The Jacquet module of the socle

`uniformSocle_normalizedJacquet_equiv_of_geometric_levi` assumes the following:

- the \(\lambda_j\) are quasicuspidal (`IsKPQuasicuspidal`);
- the \(n\)-th power of a lifted scalar \(a\) acts on \(\lambda_j\) by \(\alpha\beta^j\), with
  \(\alpha \neq 0\) and \(0 < \beta < 1\);
- \(\tau\) is a metaplectic tensor product of the \(\lambda_j\) on \(B_U\);
- for every adjacent pair \(k, k + 1\), the relative induction of the transport of \(\tau\)
  from the Levi of \(I_U\) to the Levi of the adjacent merge is reducible.

If the transport of a genuine representation \(Z\) to the Levi of the full root set
(`kpWholeLeviEquiv`) is an irreducible socle (`IsIrreducibleSocle`) of the induction of the
transport of \(\tau\), the theorem concludes that the normalized Jacquet module of \(Z\) along
\(B_U\) (`kpNormalizedJacquet`) is equivalent to \(\tau\).
`uniformSocle_normalizedJacquet_equiv_of_geometric` states the same conclusion for an
irreducible socle \(Z\) of the normalized induction `kpNormalizedInduction` of \(\tau\). Its proof
transports that socle along `kpNormalizedInductionShapeIso` and `kpWholeLeviEquiv`.

The proof follows the one for segments in the module `KPSegmentSocleUniformJacquet`. Here the
segment's block scalars are replaced by the hypothesis on the scalars \(\alpha\beta^j\). The
transport of \(\tau\) is irreducible and cuspidal (`kpMetaplecticTensor_quasicuspidal`,
`isKPStandardCuspidal_of_shape`). The central elements built from the block scalar powers act on
each word \(e\) by the scalars \(\alpha\beta^{e(i)}\). They supply the separating data of
`exists_word_separation_of_blockScalars`, and `uniformBlockScalarStandard_commute` shows that
the test elements of the singleton weights commute with the adjacent merged Levis. The theorem
`kpUniformSocle_jacquet_nonempty_equiv` then gives the equivalence on the root-subset Levi, and
`kpNormalizedJacquetShapeIso` carries it to the block shape \(B_U\).

This is the full-word clause of Kaplan, Lapid and Zou, Proposition 7.2, in the generality the
proof of Lapid and Mínguez, Appendix A, Lemma A.3 (manuscript pp. 46–47) uses: a descending line
\(\rho\nu^{b}, \rho\nu^{b - t}, \dots\) of a cuspidal \(\rho\) has block scalars in geometric
progression: for the lifted scalar \(a = \varpi^{-1}\), with \(\varpi\) a uniformizer, the ratio is
\(\beta = \lvert\varpi^{nr}\rvert^{t}\).
