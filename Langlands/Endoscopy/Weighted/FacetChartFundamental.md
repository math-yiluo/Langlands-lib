# Fundamental group and characters in chart coordinates

Let \(C\) be a chart realizing \(t\), with group \(G\) and pinned torus
\(A\). Set \(K=F^{\mathrm{sep}}\), \(X=D.X\), \(Y=\operatorname{Hom}(X,\mathbb Z)\),
and write \(L:X\to X^*(A_K)\) for the chart's weight isomorphism.
The integral coroot span for \(R\) is denoted by \(Q^\vee\subseteq Y\).
This page gives the two lattice identifications used in the
[chart image proof](FacetChartHeightImageProof.md).

## The cocharacter quotient

`presentation` uses the torus of the pinning over \(F\), before conjugating
by the chart point \(g\). Perfect duality for its split base change gives
the isomorphism `coordinates` sending \(\nu\) to
\(\chi\mapsto\langle L\chi,\nu\rangle\).
The map `toFundamental` sends \(Y\) back along this isomorphism and then to
the intrinsic fundamental group by [projection and comparison](FacetKottwitzPairing.md).
It is surjective since the quotient map is surjective and comparison is
bijective. By `Choice.corootImage_eq_corootSpan` the kernel in geometric
cocharacters is the integral coroot span. The pairing identity in the
chart sends each coroot to the corresponding functional in \(Y\), and the
chart's root index equivalence exhausts \(R\). Thus `toFundamental_ker`
gives exactly \(Q^\vee\), with any torsion in the quotient retained.

## Comparing the actions

Fix a Galois element \(\sigma\) realizing a tame operator \(\tau\).
`weyl_of_realizer` uses the normalizer calculation of
`Chart.Realizes.exists_weyl_weight` with this particular \(\sigma\).
The point \(g^{-1}\sigma(g)\) normalizes the torus by the realization
identities for conjugation and inverse conjugation. Its automorphism
gives a Weyl element \(w\). Evaluating the two characters on all geometric
torus points and using character extensionality gives
\[
  L(t(\tau)\chi)=w_{\mathrm{wt}}(\sigma(L\chi)).
\]
Keeping the realizer in this calculation permits `inertia_iff` to use the
residue action of the same \(\sigma\). The kernel of restriction to the
maximal unramified extension is precisely the inertia subgroup, so
\(\sigma\) belongs to it exactly when \(\tau.\mathrm{gamma}=1\).

For \(\mu\) corresponding to \(\nu\), transposing the displayed equality
identifies \(\mu\circ t(\tau)\) with
\(\sigma^{-1}(w_{\mathrm{cowt}}\nu)\), where \(w_{\mathrm{cowt}}\) is the
transpose in the root pairing convention. Its Weyl contribution differs
from \(\nu\) by an integral coroot combination, by
`coweightEquiv_sub_mem_corootSpan`. Equivariance of comparison therefore
gives `toFundamental_action`. Writing \(q\) for `toFundamental`, this is
\[
  q(\mu\circ t(\tau))=\sigma^{-1}q(\mu).
\]

## The characters detected by rational points

If \(\chi\) annihilates \(Q^\vee\), each generating reflection fixes
\(L\chi\). Induction gives `weyl_fixed` for every Weyl element. Consequently
the displayed character identity makes transport fixedness equivalent
to Galois fixedness of \(L\chi\). Here both directions of realization
are used, since every operator has a realizer and every Galois element
realizes an operator.

Restrictions of rational characters of \(G\) annihilate the coroots by
`LeviHeight.restrict_coroot`, and their base changes are Galois fixed.
This proves `fixed_restrict`. Conversely, `exists_restrict` descends a
fixed \(L\chi\) to a character of \(A\) using `galoisInvariantLattices`.
Its pullback to the preimage torus in the simply connected derived cover
pairs to zero with every geometric cocharacter by the kernel calculation.
Over \(K\) that torus splits, so perfect duality makes the pullback zero.
Faithfulness of base change gives the same vanishing over \(F\).
The descent criterion `MarkedCharacters.mem_range_of_sc_zero` now extends
the character to \(G\). This argument uses the separable closure and
works in either characteristic.
