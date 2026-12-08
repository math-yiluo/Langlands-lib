# Composite unit matching for unramified cyclic induction from the fundamental lemma

Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)*, §7.8 (printed pp. 169–171), extend the fundamental lemma from
places inert in \(E\) to unramified places \(v\) where \(E_v\) is a product
of fields. They identify \(E_v\) with \((E'_v)^{p}\) for a cyclic extension
\(E'_v/F_v\) of degree \(q\) (with \(d = pq\)), embed
\(H' = \mathrm{GL}(mp, E'_v)\) into \(G_v\) by juxtaposing coordinates,
note that this embedding is conjugate by an element of \(K_v\) to one
coming from an identification of integer rings, so that the field
fundamental lemma applies to \(H'\), and then descend from \(H'\) to its
Levi subgroup \(\mathrm{GL}(m, E'_v)^{p} \cong \mathrm{GL}(m, E_v) = H_v\)
by the constant term, which takes the unit of \(\mathcal H(H')\) to the
unit of \(\mathcal H(H_v)\) (p. 171). This module carries out the unit case of this
argument for finite extensions of \(\mathbb Q_\ell\). It derives, from the
Library proposition `CyclicInductionFundamentalLemmaStatement` (module
`Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement`), that the
characteristic functions of \(\mathrm{GL}_{m(p+1)q}(\mathcal O_P)\) and
\(\mathrm{GL}_m(\mathcal O_E)\) match. In Lean the algebra \(E\) has
\(p + 1\) factors. The module does not prove the fundamental lemma: it is a
premise of the statement.

## Auxiliary results

- `mem_integer_iff_residueNormalizedAbsoluteValue_le_one`: in a
  nonarchimedean local field, \(x\) lies in the valuation ring exactly when
  its residue-normalized absolute value is at most one.
- `map_eq_one_of_ker_eq_normSubgroup`: a character \(\kappa\) of
  \(F^\times\) whose kernel is the norm group of \(E'\) is trivial on every
  norm \(N_{E'/F}(y)\).
- `compositeCoordinate_wrap`: let \(c : E \cong E'^{\,p+1}\) be an
  isomorphism of \(F\)-algebras with
  \(c(\sigma x)_j = c(x)_{j+1}\) for \(j < p\) and
  \(c(\sigma x)_p = \tau(c(x)_0)\). If \(\sigma x = \varepsilon x\) for a
  scalar \(\varepsilon \in E\) all of whose coordinates equal
  \(\varepsilon'\), the conclusion is
  \(\tau(c(x)_0) = \varepsilon'^{\,p+1} c(x)_0\). The proof first obtains
  \(c(x)_k = \varepsilon'^{\,k} c(x)_0\) by iterating the shift.
- `compositeCoordinate_eigen`: for \(q > 0\), if
  \(\sigma e_0 = (-1)^{m((p+1)q-1)} e_0\), then
  \(\tau(c(e_0)_0) = (-1)^{m(p+1)(q-1)} c(e_0)_0\). This is the previous
  item with \(\varepsilon = (-1)^{m((p+1)q-1)}\) and the parity identity
  \(m((p+1)q-1)(p+1) = m(p+1)(q-1) + mq\,p(p+1)\), where \(p(p+1)\) is
  even.
- `compositeBlockEquiv_preimage_leviIntegralCompacts`: if a subring
  \(O_E \subseteq E\) consists of the elements all of whose coordinates
  \(c(y)_k\) are integral, then the preimage of the integral points of the
  Levi subgroup \(\mathrm{GL}_m(E')^{p+1}\) under the block coordinates
  `compositeBlockEquiv hm c` is \(\mathrm{GL}_m(O_E)\)
  (`GeneralLinearGroup.integralSubgroup (Fin m) O_E`).

All groups over \(\ell\)-adic fields carry the canonical topologies of the
fields (`heckeFieldTopology` and the related local instances), as in
`CyclicInductionFundamentalLemmaStatement`.

## Main theorem

`areWeightedTransferMatching_padicCompositeUnit` takes
`CyclicInductionFundamentalLemmaStatement` and the following data:

- finite extensions \(P \subseteq Q\) of \(\mathbb Q_\ell\) (as
  `PadicField`s) with equal ramification indices, \(Q\) carrying the module
  topology over \(P\), and a generator \(\tau\) making \(Q/P\) cyclic of
  degree \(q\);
- a commutative topological \(P\)-algebra \(E\) with a generator
  \(\sigma\) making it cyclic of degree \((p+1)q\), and an isomorphism of
  \(P\)-algebras \(c : E \cong Q^{p+1}\), continuous with continuous
  inverse, with \(c(\sigma x)_j = c(x)_{j+1}\) for \(j < p\) and
  \(c(\sigma x)_p = \tau(c(x)_0)\);
- a Borel measurable structure on \(\mathrm{GL}_m(E)\), and \(m > 0\)
  with \(m(p+1)q < \ell\);
- the subring \(O_E \subseteq E\) of elements \(y\) with
  \(|c(y)_k| \le 1\) for all \(k\);
- a \(P\)-basis \(b\) of \(E\) such that \(y \in O_E\) exactly when all
  \(b\)-coordinates of \(y\) have absolute value at most one, and a
  \(P\)-basis \(b'\) of \(Q\) such that \(|z| \le 1\) exactly when all
  \(b'\)-coordinates of \(z\) have absolute value at most one;
- a character \(\kappa\) of \(P^\times\) whose kernel is the norm group of
  \(Q\);
- \(e_0 \in E\) with \(\sigma e_0 = (-1)^{m((p+1)q-1)} e_0\) and
  \(|c(e_0)_0| = 1\);
- Haar measures \(\mu_G\) on \(\mathrm{GL}_{m(p+1)q}(P)\) and \(\mu_H\) on
  \(\mathrm{GL}_m(E)\) giving \(\mathrm{GL}_{m(p+1)q}(\mathcal O_P)\)
  (`standardMaximalCompact`) and \(\mathrm{GL}_m(O_E)\) volume one.

All absolute values are residue-normalized
(`LocalField.residueNormalizedAbsoluteValue`). The theorem concludes that
the indicators of \(\mathrm{GL}_{m(p+1)q}(\mathcal O_P)\) and
\(\mathrm{GL}_m(O_E)\) match (`AreWeightedTransferMatching`) for the
restriction embedding `algebraRestrictionEmbedding b m`, the weight
\(\kappa \circ \det\), the transfer factor
`algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue P.Carrier) b κ σ e₀`
and \(\mu_G\), \(\mu_H\).

Proof.

1. By `mem_integer_iff_residueNormalizedAbsoluteValue_le_one`, \(O_E\) is
   the set of elements whose coordinates lie in the valuation ring of
   \(Q\). By `compositeBlockEquiv_preimage_leviIntegralCompacts`,
   \(\mathrm{GL}_m(O_E)\) is the preimage of the integral points of the
   Levi subgroup.
2. `exists_integral_conj_algebraRestrictionEmbedding_composite` (module
   `Langlands.BaseChange.CyclicInductionCompositeIntegralConjugator`),
   applied with the valuation rings of \(P\) and \(Q\), gives
   \(x \in \mathrm{GL}_{m(p+1)q}(\mathcal O_P)\) conjugating the
   reindexed restriction along \(b'\) of the block diagonal element
   into the restriction along \(b\).
3. Since \(Q/P\) is cyclic of degree \(q\), \(q = \dim_P Q > 0\), and
   `compositeCoordinate_eigen` gives
   \(\tau(c(e_0)_0) = (-1)^{m(p+1)(q-1)} c(e_0)_0\).
4. `areWeightedTransferMatching_unit_of_fundamentalLemma` (module
   `Langlands.BaseChange.CyclicInductionFieldUnitMatching`), applied with
   \(n = m(p+1)\), \(d = q\), the basis \(b'\) and the unit \(c(e_0)_0\),
   gives unit matching between \(\mathrm{GL}_{m(p+1)q}(P)\) and
   \(\mathrm{GL}_{m(p+1)}(Q)\) for every pair of unit-mass Haar measures.
5. After rewriting \(\mathrm{GL}_m(O_E)\) as in step 1,
   `areWeightedTransferMatching_compositeUnit` (module
   `Langlands.BaseChange.CyclicInductionCompositeUnitMatching`) descends
   this matching to \(\mathrm{GL}_m(E)\). It uses \(x\), the triviality of
   \(\kappa\) on norms from \(Q\) (`map_eq_one_of_ker_eq_normSubgroup`)
   and the eigenvector condition on \(e_0\).

## Statement

`CyclicInductionPadicCompositeUnitMatchingStatement` (universe levels `u`
of \(P\), `v` of \(Q\) and `w` of \(E\)) is the implication from
`CyclicInductionFundamentalLemmaStatement.{u, v}` to the conclusion of the
main theorem, for all the data above. `cyclicInductionPadicCompositeUnitMatching`
proves it by `areWeightedTransferMatching_padicCompositeUnit`.
