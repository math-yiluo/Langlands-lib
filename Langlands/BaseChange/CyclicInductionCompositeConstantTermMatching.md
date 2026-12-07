# Constant terms as matching tests at composite places

This module carries out the descent of Henniart–Herb, *Automorphic
Induction for GL(n) (over Local Nonarchimedean Fields)*, §7.8 (printed
pp. 170–171), with the constant term, over nonarchimedean local fields.
Let \(E'/F\) be a cyclic extension of nonarchimedean local fields of
degree \(q\), and let \(E \simeq E'^{\,p+1}\) be a cyclic \(F\)-algebra of
degree \((p+1)q\). A test on \(G = \mathrm{GL}_{m(p+1)q}(F)\) that matches
a Schwartz–Bruhat test \(f'\) on \(H' = \mathrm{GL}_{m(p+1)}(E')\) then
matches, on \(H = \mathrm{GL}_m(E)\), the normalized constant term
\(f'_{M'}\) of \(f'\) along the block upper triangular parabolic with
Levi \(M' = \mathrm{GL}_m(E')^{p+1}\). Here \(f'_{M'}\) is composed with the
block coordinates \(H \simeq M'\). This is the step "it only remains to
descend from \(H\) to its Levi subgroup" of the source, with their
\(p\) copies of \(E'\) written as \(p+1\) copies.

## Continuity of restriction of scalars

- `continuous_algebraRestrictionMatrix_of_isModuleTopology`: if \(E'\)
  carries the module topology over \(F\), the restriction of scalars
  `algebraRestrictionMatrixAlgHom b' n` from \(M_n(E')\) to
  \(M_{nq}(F)\) along a basis \(b'\) is continuous. Each entry of the
  image is a coordinate of \(b'\), which is continuous for the module
  topology, applied to the product of an entry with a basis vector.
- `continuous_algebraRestrictionEmbedding_of_isModuleTopology`: the
  restriction embedding `algebraRestrictionEmbedding b' n` from
  \(\mathrm{GL}_n(E')\) to \(\mathrm{GL}_{nq}(F)\) is continuous, by the
  continuity of the matrix map on the units and their inverses.

## Composite matching

`areWeightedTransferMatching_compositeConstantTerm` assumes the
following.

- \(\sigma\) makes \(E\) cyclic of degree \((p+1)q\), \(\tau\) makes
  \(E'\) cyclic of degree \(q\), and \(c : E \simeq E'^{\,p+1}\) is an
  \(F\)-algebra isomorphism. It is continuous with continuous inverse,
  and \(c(\sigma x)_j = c(x)_{j+1}\) for \(j < p\) and
  \(c(\sigma x)_p = \tau(c(x)_0)\).
- \(\kappa\) is a character of \(F^\times\) trivial on the norms from
  \(E'\), and \(\sigma e_0 = (-1)^{m((p+1)q-1)} e_0\).
- \(x\) conjugates the restriction embedding along \(b\) to the
  reindexed restriction along \(b'\) of the block diagonal element.
- The weight \(\omega'\), the measure \(\mu_{G'}\) and the test
  \(\varphi'\) on \(\mathrm{GL}_{m(p+1)q}(F)\) are \(\omega\), \(\mu_G\)
  and \(\varphi\) on \(\mathrm{GL}_{m((p+1)q)}(F)\) pulled back by
  \(g \mapsto x\,\mathrm{reindex}(g)\,x^{-1}\).
- \(\mu_{H'}\) is a Haar measure on \(\mathrm{GL}_{m(p+1)}(E')\) giving
  `integralGL E' (m * (p + 1))` volume one. The block coordinates
  `compositeBlockEquiv hm c` carry \(\mu_H\) to the normalized Levi measure
  `orbitalDescentLeviHaar`.
- \(\varphi'\) and \(f'\) match for the restriction embedding along
  \(b'\), the weight \(\omega'\) and the factor
  `algebraInductionTransferFactor` of \(E'/F\) at \(c(e_0)_0\). This factor
  uses the residue-normalized absolute value of \(F\).

Then \(\varphi\) and
`normalizedParabolicConstantTerm E' B f' ∘ compositeBlockEquiv hm c`
match for the restriction embedding along \(b\), the weight \(\omega\) and
the factor of \(E/F\) at \(e_0\). Here `B` is
`cyclicInductionSplitBlockShape m (p + 1) hm`.

The proof applies `areWeightedTransferMatching_composite` of
`Langlands.BaseChange.CyclicInductionCompositeOrbitalDescent`. Its
descent hypothesis comes from `nonarchimedeanParabolicOrbitalDescent`
over \(E'\), which gives
\[
  |D_{\mathrm{rel}}(z)|_{E'}^{1/2}\, O^{H'}(\mathrm{lev}\, z, f')
    = O^{M'}(z, f'_{M'}).
\]
The absolute value of \(E'\) is that of \(F\) composed with the norm
(`TwistedLocalDescent.residueNormalizedAbsoluteValue_norm`). So this is the
factor \(|N_{E'/F} D_{\mathrm{rel}}(z)|_F^{1/2}\) required there. Haar
measures on \(\mathrm{GL}_n\) of a nonarchimedean local field are right
invariant (`TwistedLocalDescent.isMulRightInvariant_generalLinear`), and
the restriction embedding along \(b'\) is continuous by the first
section.

## Statement

`CyclicInductionCompositeConstantTermMatchingStatement` states the
conclusion of `areWeightedTransferMatching_compositeConstantTerm` for
all nonarchimedean local fields \(F\) and \(E'\) with \(E'\) finite
over \(F\) and carrying the module topology, all topological
\(F\)-algebras \(E\), and data as above. Its universe parameters are
those of \(F\), \(E\) and \(E'\). It is proved by
`cyclicInductionCompositeConstantTermMatching`.
