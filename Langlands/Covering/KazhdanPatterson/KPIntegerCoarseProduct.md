# The two-block shape \((kr, 2r)\) refined into \(k + 2\) blocks of size \(r\)

This module sets up the shapes, the families and the transport lemmas for the product of two
descending lines at an integer ratio of reducibility points. The covers form the family
`G s = (K s) ⊗ determinantTwist H c` of \(\mathrm{GL}_s(F)\), over a nonarchimedean local field
\(F\), with coefficients \(\mu_n(F)\). Fix \(k, r > 0\).

## Shapes

- `kpIntegerCoarseShape hk h`: the two-block shape \((kr, 2r)\) of \(\mathrm{GL}_{(k+2)r}\)
  (`BlockShape.ofPair`).
- `kpIntegerCoarseRefinement hk h`: the refinement of its first block into the uniform shape with
  \(k\) blocks of size \(r\) and of its second block into the uniform shape with \(2\) blocks of
  size \(r\).
- `kpIntegerCoarseRefinement_length_pos`, `kpIntegerCoarseRefinement_size`: each inner shape has
  positive length and blocks of size \(r\).
- `kpIntegerCoarse_flatten_length`, `kpIntegerCoarse_flatten_size`, `kpIntegerCoarse_flatten_eq`:
  the flattened refinement has \(k + 2\) blocks of size \(r\) and equals the uniform shape
  `BlockShape.uniform (k + 2) r h`.
- `kpIntegerCoarse_roots_subset`: the root subset of the uniform shape is contained in the root
  subset of \((kr, 2r)\) (`leviRootSubsetEquiv_flatten_subset`).

## Transport of tensor products

`exists_isGenuineMetaplecticTensorProduct_of_heq_uniform`: let the normalized Jacquet module of
\(\delta\) along the uniform shape with \(m\) blocks of size \(d\) be a metaplectic tensor product
of a family \(\rho'\) for some comparison. Let \(S'\), \(\alpha'\) and \(\pi'\) be heterogeneously
equal to that shape, to \(\rho'\) and to \(\delta\), over a rank \(s = md\). Then the normalized
Jacquet module of \(\pi'\) along \(S'\) is a metaplectic tensor product of \(\alpha'\) for any
comparison on \(S'\). The proof substitutes the equalities and changes the comparison by
`isGenuineMetaplecticTensorProduct_iff_of_comparison`.

## Genuine subrepresentations of a uniform induction

`exists_genuine_of_injective_uniformInduction`: let \(\tau\) be a genuine representation of the
uniform covered Levi with \(m\) blocks of size \(d\). Let \(V\) be an irreducible smooth
representation of the covered Levi of the full root set with an injective intertwiner into the
induction of the transport of \(\tau\). Then \(V\) is isomorphic to the pullback
(`kpWholeLeviEquiv`) of an irreducible admissible genuine representation \(\pi\) of the cover. If
\(V\) is unitarizable, so is \(\pi\). The coefficient group \(\mu_n(F)\) acts on the normalized
induction of \(\tau\) by the faithful character \(\varepsilon\). Through
`kpNormalizedInductionShapeIso` and the injective intertwiner it acts on \(V\) by the same
scalars, so `kpWholeLeviGenuineRep` makes \(V\) genuine. Admissibility comes from
`kpStandardLevi_isAdmissible_of_isIrreducible`.

## The fine family

Let \(\rho\) be a genuine representation of the Kazhdan–Patterson cover of rank \(r\) in the family
`KPFamilyRep`, and \(s\) real.

- `kpIntegerFineFamily hk h ρ s`: on the \(k + 2\) blocks of the flattened refinement, the
  reordered integer comparison word \(\rho\nu^{sx}\) with labels
  \(x = k, k - 1, \dots, 1, k + 1, 0\). This is `comparisonWordFamily` with \(a = k + 1\), read
  through `reducibilityComparisonReorder k` and cast to the block sizes by `rankCastRep`.
- `heq_kpIntegerFineFamily`: the fine family is heterogeneously equal to the reordered
  comparison word on `BlockShape.uniform (k + 2) r h`.
- `kpIntegerCoarse_flattenIndex_zero`, `kpIntegerCoarse_flattenIndex_one`: the flattened index of
  block \(j\) of the inner refinement of the first, resp. second, coarse block is \(j\), resp.
  \(k + j\).
- `heq_nested_kpIntegerFineFamily_zero`: on the first coarse block, the nested fine family
  (`nestedRankRep`) is the descending line \(\rho\nu^{sk - si}\), \(i < k\).
- `heq_nested_kpIntegerFineFamily_one`: on the second coarse block, it is the pair
  \(\rho\nu^{s(k+1)}, \rho\nu^{0}\), written \(\rho\nu^{s(k+1) - s(k+1)i}\), \(i < 2\).

These are the groupings of the proof of Lapid and Mínguez, Appendix A, Lemma A.3 (manuscript
pp. 46–47, display (A.1)), in its integer case. There the comparison word splits into the segment
with labels \(k, \dots, 1\) and the pair with labels \(a = k + 1\) and \(0\).
