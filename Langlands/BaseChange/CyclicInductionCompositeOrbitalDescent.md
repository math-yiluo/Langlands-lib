# Matching through an intermediate group and a Levi descent

This module proves the descent step of Henniart–Herb, *Automorphic
Induction for GL(n) (over Local Nonarchimedean Fields)*, §7.8 (printed
pp. 170–171). There the cyclic algebra \(E\) of degree \(d = pq\) over a
local field \(F\) is isomorphic to \(E'^{\,p}\) for a cyclic field
extension \(E'/F\) of degree \(q\). Then \(H = \mathrm{GL}_m(E)\) is
identified with the Levi subgroup \(M' = \mathrm{GL}_m(E')^p\) of the
block upper triangular parabolic subgroup of
\(H' = \mathrm{GL}_{mp}(E')\), and \(H'\) embeds in
\(G = \mathrm{GL}_{md}(F)\) by restriction of scalars from \(E'\). Henniart and Herb
match a test on \(G\) with a test \(f'\) on \(H'\) by the fundamental
lemma for \(E'/F\). They then descend from \(H'\) to \(M'\) by the
constant term (the standard descent argument, their reference
[Si, 4.7.5]):
\[
  |D_{H'/M'}(z)|^{1/2}\, O^{H'}(z, f') = O^{M'}(z, f'_{M'}).
\]
Their Lemma compares the transfer factors. In the Library that
comparison is `algebraInductionTransferFactor_composite` in
`Langlands.BaseChange.CyclicInductionCompositeTransferFactor`. The
present module combines the factor identity, the descent identity and
the matching on \(H'\) into a matching on \(H\).

Matching is `AreWeightedTransferMatching`: at each regular semisimple
image, the transfer factor times the \(\omega\)-weighted orbital integral
on \(G\) equals the orbital integral on \(H\), for all compatible
quotient measures. The module takes the descent identity, the matching on
\(H'\) and the test \(\psi\) on \(M'\) as hypotheses. It does not
construct the constant term.

## Abstract descent

`areWeightedTransferMatching_of_leviDescent` works with a block shape
`B` of \(\mathrm{GL}_n(E')\) and its Levi `B.Levi E'` with the embedding
`B.leviEmbedding E'`. Its data are:

- embeddings \(\iota : \mathrm{GL}_m(E) \to \mathrm{GL}_{md}(F)\) and
  \(\iota' : \mathrm{GL}_n(E') \to \mathrm{GL}_{nk}(F)\), with \(\iota'\)
  continuous;
- isomorphisms of topological groups
  \(e_H : \mathrm{GL}_m(E) \simeq M'\) and
  \(e_G : \mathrm{GL}_{nk}(F) \simeq \mathrm{GL}_{md}(F)\) with
  \(e_G(\iota'(\mathrm{lev}(e_H\gamma))) = \iota(\gamma)\);
- the condition that, when \(\iota(\gamma)\) is regular semisimple, so
  are \(\mathrm{lev}(e_H\gamma)\) and its image under \(\iota'\);
- a weight \(\omega\) on \(\mathrm{GL}_{md}(F)\), factors \(\Delta\) on
  \(\mathrm{GL}_m(E)\) and \(\Delta'\) on \(\mathrm{GL}_n(E')\), and a
  function \(r\) on \(M'\) with
  \(\Delta(\gamma) = \Delta'(\mathrm{lev}(e_H\gamma))\, r(e_H\gamma)\) at
  the regular points;
- tests \(\varphi\) on \(\mathrm{GL}_{md}(F)\), \(f'\) on
  \(\mathrm{GL}_n(E')\) and \(\psi\) on \(M'\), measures \(\mu_G\),
  \(\mu_H\), and a Haar measure \(\mu_{H'}\) that is right invariant.

Assume that \(\varphi \circ e_G\) and \(f'\) match for \(\iota'\), the
weight \(\omega \circ e_G\), the factor \(\Delta'\) and the measures
\(e_G^{-1}{}_*\mu_G\), \(\mu_{H'}\). Assume also the descent identity
\(r(z)\, O^{H'}(\mathrm{lev}\, z, f') = O^{M'}(z, \psi)\) at every \(z\)
with \(\mathrm{lev}\, z\) regular semisimple. This identity is required for
every pair of compatible quotient measures whose centralizer measures
correspond. Then \(\varphi\) and \(\psi \circ e_H\) match for \(\iota\),
\(\omega\) and \(\Delta\).

The proof fixes \(\gamma\) and transports measures:

- The centralizer and quotient measures of \(\gamma\) in \(H\) go to
  \(e_H\gamma\) in \(M'\) (`isCompatible_map` with `centralizerEquiv` and
  `quotientEquiv` of `Langlands.BaseChange.WeightedOrbitalEquiv`).
- The centralizer of the regular block diagonal element
  \(\mathrm{lev}(e_H\gamma)\) lies in the Levi
  (`glCentralizer_le_leviSubgroup_of_isRegularSemisimple`), so
  `leviCentralizerEquiv` identifies the two centralizers. The centralizer
  is closed, so `compatibleMeasureExists` gives a compatible quotient
  measure in \(H'\).
- The measures on the side of \(G\) go along \(e_G^{-1}\). The matching
  on \(H'\) applies at \(e_G^{-1}\iota(\gamma) = \iota'(\mathrm{lev}(e_H\gamma))\).
- `integrable_and_weightedOrbitalIntegral_map` and
  `integrable_and_twistedOrbitalIntegral_map_equiv` bring the weighted
  orbital integral and the orbital integral back along \(e_G\) and
  \(e_H\). The weight \(\omega \circ e_G\) is trivial on the centralizer of
  \(e_G^{-1}\iota(\gamma)\) exactly when \(\omega\) is trivial on the
  centralizer of \(\iota(\gamma)\).

## The composite case

For a topological \(F\)-algebra isomorphism
\(c : E \simeq E'^{\,p}\), `compositeBlockContinuousEquiv` is
`compositeBlockEquiv` of
`Langlands.BaseChange.CyclicInductionCompositeCoordinates` as an
isomorphism of topological groups
\(\mathrm{GL}_m(E) \simeq \mathrm{GL}_m(E')^p\), when \(c\) and
\(c^{-1}\) are continuous. `compositeBlockContinuousEquiv_apply` says
that it agrees with `compositeBlockEquiv`.
`conjReindexContinuous h x` is
\(g \mapsto x \cdot \mathrm{reindex}(g) \cdot x^{-1}\) from
\(\mathrm{GL}_N(F)\) to \(\mathrm{GL}_l(F)\) for \(N = l\), as an
isomorphism of topological groups.

`areWeightedTransferMatching_composite` applies the abstract descent with
the block shape `cyclicInductionSplitBlockShape m (p + 1) hm` of \(p+1\)
blocks of size \(m\). It uses
\(e_H\) = `compositeBlockContinuousEquiv`,
\(e_G\) = `conjReindexContinuous` along
\(m(p+1)q = m((p+1)q)\), and
\(r(z) = a_F\bigl(N_{E'/F}\, D_{\mathrm{rel}}(z)\bigr)^{1/2}\), where
\(D_{\mathrm{rel}}\) is `relativeParabolicDiscriminant`. The hypotheses
are the following.

- \(\sigma\) makes \(E\) cyclic of degree \((p+1)q\) and \(\tau\) makes
  \(E'\) cyclic of degree \(q\).
- The coordinates satisfy \(c(\sigma x)_j = c(x)_{j+1}\) for \(j < p\)
  and \(c(\sigma x)_p = \tau(c(x)_0)\). These are the coordinates produced
  by `exists_localCyclicProductCoordinates`.
- \(a_F\) is nonnegative, \(\kappa\) is trivial on the norms from
  \(E'\), and \(\sigma e_0 = (-1)^{m((p+1)q-1)} e_0\).
- Conjugating the reindexed restriction along \(b'\) of the block
  diagonal element by \(x\) gives the restriction of \(\gamma\) along \(b\). Such
  an \(x\) is given by
  `exists_conj_algebraRestrictionEmbedding_composite`.
- The weight, measure and test on \(\mathrm{GL}_{m(p+1)q}(F)\) are those
  on \(\mathrm{GL}_{m((p+1)q)}(F)\) pulled back by
  \(g \mapsto x\,\mathrm{reindex}(g)\,x^{-1}\).

The factor identity is `algebraInductionTransferFactor_composite`. The
regularity condition is `isRegularSemisimple_compositeLevi`. The
compatibility \(e_G \circ \iota' \circ \mathrm{lev} \circ e_H = \iota\) is
the defining property of \(x\). Henniart and Herb change the embedding by
an element of the maximal compact subgroup and use that the character is
trivial on its determinant. Here the weight is carried along the
conjugation instead, so no condition on the determinant of \(x\) is
needed.

## Statement

`CyclicInductionCompositeOrbitalDescentStatement` states the conclusion
of `areWeightedTransferMatching_composite` for all fields \(F\),
topological \(F\)-algebras \(E\), finite field extensions \(E'\) of
\(F\), and data as above. Its universe parameters are those of \(F\),
\(E\) and \(E'\). It is proved by `cyclicInductionCompositeOrbitalDescent`.
