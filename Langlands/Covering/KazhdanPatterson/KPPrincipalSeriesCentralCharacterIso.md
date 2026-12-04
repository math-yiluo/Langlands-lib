# Genuine principal series depend only on the central character

The module `Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesCentralCharacterIso`
proves that the isomorphism class of a genuine principal series of a cover of
\(\mathrm{GL}_r(F)\) depends only on the restriction of the inducing character
to the centre of the covered torus.

## Setting

\(F\) is a nonarchimedean local field, \(\sigma\) a central cocycle of
\(\mathrm{GL}_r(F)\) with values in \(\mu_n(F)\), with \(n\ne0\) in \(F\), `D`
an open local splitting and `ε` a faithful coefficient character. A
`KPPrincipalSeriesCharacter σ D ε` consists of a maximal commutative subgroup
\(\Omega\) of the covered diagonal torus \(\widetilde T\) and a continuous
genuine character \(\omega'\) of \(\Omega\). Its `centralCharacter` is the
restriction \(\omega\) of \(\omega'\) to the centre \(Z(\widetilde T)\), its
`torusRepresentation` is the representation of \(\widetilde T\) induced from
\(\omega'\), and its `principalSeries` is the normalized parabolic induction
of that representation along the upper triangular Borel subgroup.

## Results

- `KPPrincipalSeriesCharacter.nonempty_torusRepresentation_iso`: if two such
  data \(P,Q\) have the same central character, their torus representations
  are isomorphic. The two maximal commutative subgroups may differ.
- `KPPrincipalSeriesCharacter.nonempty_principalSeries_iso`: under the same
  hypothesis the genuine principal series of \(P\) and \(Q\) are isomorphic.

## Proof

Since \(n\ne0\) in \(F\), the covered torus is of Heisenberg type
(`isHeisenbergType_leviPreimage_singletons`), and a maximal commutative
subgroup is Lagrangian (`isLagrangian_of_isMaximalCommutative`). The
coefficients lie in the centre and the inducing characters restrict to `ε`
there, so each inducing character is injective on the coefficient subgroup.
By `isIrreducible_smoothInduced_lagrangian` both torus representations are
irreducible.

The centre of \(\widetilde T\) acts on the representation induced from
\(\omega'_P\) through \(\omega_P\)
(`smoothInduced_lagrangian_apply_of_mem_center`), and \(\omega_P=\omega_Q\).
Hence `rank_intertwiningMap_smoothInduced` (Stone–von Neumann together with
Schur's lemma) shows that the intertwiners from the torus representation of
\(P\) to that of \(Q\) form a space of rank one. A nonzero intertwiner
between irreducible representations is bijective
(`Representation.IsIrreducible.bijective_or_eq_zero`), so it is an
isomorphism of smooth representations. Normalized induction
`kpNormalizedInduction` is a functor, and it carries this isomorphism to an
isomorphism of the principal series.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), 35–142, [doi:10.1007/BF02698770](https://doi.org/10.1007/BF02698770).
On p. 58 (PDF p. 25) they observe that the class of \(V(\omega')\) depends
only on \(\omega\), because the class of the induced torus representation
does, by the Stone–von Neumann theorem of §0.3.
