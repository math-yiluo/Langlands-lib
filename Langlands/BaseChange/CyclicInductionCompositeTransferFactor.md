# The cyclic induction factor over a product of copies of a field

This module compares the cyclic induction transfer factor
`algebraInductionTransferFactor` of a cyclic \(F\)-algebra \(E\) of degree
\((p+1)q\) with the factor of a cyclic field extension \(E'/F\) of degree
\(q\). It assumes an \(F\)-algebra isomorphism
\(c : E \simeq E'^{\,p+1}\) along which the generator \(\sigma\) of \(E\)
shifts the coordinates. The last coordinate wraps to the first through
the generator \(\tau\) of \(E'\):
\[
  c(\sigma x)_j = c(x)_{j+1} \ (j < p), \qquad c(\sigma x)_p = \tau\bigl(c(x)_0\bigr).
\]
These are the coordinates produced by `exists_localCyclicProductCoordinates`.
For \(\gamma \in \mathrm{GL}_m(E)\), write \(z = (z_0, \dots, z_p)\) for its blocks
`compositeBlockEquiv hm c γ` in \(\mathrm{GL}_m(E')^{p+1}\) and
\(\gamma' \in \mathrm{GL}_{m(p+1)}(E')\) for the block diagonal element.
The comparison follows the Lemma of Henniart–Herb, *Automorphic Induction
for GL(n) (over Local Nonarchimedean Fields)*, §7.8 (printed
pp. 170–171).

## Combinatorics and coordinates

- `orderedPairProduct_lex` splits an ordered pair product
  \(\prod_{i<j} R(i,j)\) over an index enumerated lexicographically by
  pairs \((u, a)\). One factor collects the pairs with \(u < u'\) and all
  \(a, b\). The other collects the pairs with \(u = u'\) and \(a < b\).
- `lexIndexEquiv n q` is the enumeration \((u, a) \mapsto a + nu\) of
  \(\{0,\dots,q-1\} \times \{0,\dots,n-1\}\). The lemmas
  `lexIndexEquiv_lt_iff`, `lexIndexEquiv_div` and `lexIndexEquiv_mod` give
  its order, quotient and remainder.
- `compositeCoordinates_pow` iterates the shift:
  \(c(\sigma^i x)_j = \tau^{\lfloor (j+i)/(p+1) \rfloor}\bigl(c(x)_{(j+i) \bmod (p+1)}\bigr)\).

## Discriminant

- `norm_weylDiscriminantRing_composite` shows that the norm from \(E\) to
  \(F\) of the Weyl discriminant of \(\gamma\) is the product over the blocks
  of the norms from \(E'\) of the Weyl discriminants of \(z_k\).
- `isRegularSemisimple_compositeLevi` shows the following. If the
  restriction of \(\gamma\) to \(\mathrm{GL}_{m(p+1)q}(F)\) is regular
  semisimple, then so are \(\gamma'\) and its restriction from \(E'\) to
  \(F\). The proof conjugates by the element of
  `exists_conj_algebraRestrictionEmbedding_composite`.
- `algebraInductionDiscriminantRatio_composite` concerns the positive
  ratio \(|D_{G}(\gamma)|^{1/2} / |N_{E/F} D_H(\gamma)|^{1/2}\)
  (`algebraInductionDiscriminantRatio`) for an absolute value
  \(a_F\). This ratio for \(\gamma\) over \(E\) equals the ratio for \(\gamma'\) over
  \(E'\) times \(a_F\bigl(N_{E'/F}\,D_{\mathrm{rel}}(z)\bigr)^{1/2}\). Here
  \(D_{\mathrm{rel}}\) is `relativeParabolicDiscriminant` of the block shape
  `cyclicInductionSplitBlockShape m (p + 1) hm`. The proof factors the
  Weyl discriminant of \(\gamma'\) into the block discriminants and the
  relative discriminant (`weylDiscriminant_leviEmbedding`).

## Phase

- `compositeResultantProduct_eval_zero` evaluates the first coordinate of the
  resultant product `cyclicAlgebraResultantProduct σ ((p + 1) * q) γ`.
  It equals the ordered pair product over \(0 \le i < j < (p+1)q\) of the
  resultants of the characteristic polynomials of the block
  \(i \bmod (p+1)\) conjugated by \(\tau^{\lfloor i/(p+1) \rfloor}\) and the block
  \(j \bmod (p+1)\) conjugated by \(\tau^{\lfloor j/(p+1) \rfloor}\)
  (`LeviTransferFactor.blockResultant`).
- `orderedPairProduct_compositeBlockResultant` regroups this product
  lexicographically. The pairs with distinct powers of \(\tau\) give the
  resultant product of \(\gamma'\) over \(E'\)
  (`LeviTransferFactor.cyclicResultantProduct_leviEmbedding`). The pairs
  with equal powers give
  \(\prod_{k<l} N_{E'/F}\operatorname{Res}(\chi_{z_k}, \chi_{z_l})\)
  (`LeviTransferFactor.prod_blockResultant_diag`).
- `algebraInductionTransferFactor_composite` is the main result. Assume
  \(\sigma\) and \(\tau\) are cyclic of degrees \((p+1)q\) and \(q\), and
  \(\sigma e_0 = (-1)^{m((p+1)q-1)} e_0\). Assume the character \(\kappa\) of
  \(F^\times\) is trivial on the norms from \(E'\). If the restriction of
  \(\gamma\) is regular semisimple, then
  \[
    \Delta_{E}(\gamma; e_0) = \Delta_{E'}\bigl(\gamma'; c(e_0)_0\bigr)\cdot
      a_F\bigl(N_{E'/F}\,D_{\mathrm{rel}}(z)\bigr)^{1/2},
  \]
  where both factors are `algebraInductionTransferFactor`, for the bases
  \(b\) of \(E\) and \(b'\) of \(E'\). The element \(e_0\) need not be a
  unit.

The proof of the phase identity goes as follows. By the eigensign of
\(e_0\) and `cyclicAlgebraResultantProduct_map_generator`, the argument
\(w = e_0 \cdot \tilde\Delta(\gamma)\) is fixed by \(\sigma\), so it is the
image of some \(t \in F\). Its first coordinate shows that
\(c(e_0)_0 \cdot \tilde\Delta(\gamma') \cdot N = t\), where
\(N = \prod_{k<l} N_{E'/F}\operatorname{Res}(\chi_{z_k}, \chi_{z_l})\).
The characteristic polynomials of distinct blocks are coprime
(`pairwise_isCoprime_charpoly_of_isRegularSemisimple`), so \(N \neq 0\).
Since \(N\) is a norm from \(E'\), \(\kappa(N) = 1\). Both phases are
then \(\kappa(t)\) when \(t \neq 0\), and both vanish when \(t = 0\).

## Statement

`CyclicInductionCompositeTransferFactorStatement` states the identity of
`algebraInductionTransferFactor_composite` for all fields \(F\), algebras
\(E\), finite field extensions \(E'\) and data as above. It is proved by
`cyclicInductionCompositeTransferFactor`.
