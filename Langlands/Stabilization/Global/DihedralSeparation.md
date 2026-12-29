# Separation of constituents in the ordinary dihedral comparison

`DihedralSeparationStatement` concerns the test functions needed to read
individual multiplicities in the split type (a) comparison. The source of
this comparison is Arthur, *The Endoscopic Classification of Representations*,
§3.3, p. 143, (3.3.9)–(3.3.10), together with Labesse and Langlands,
*L-indistinguishability for SL(2)*, pp. 762, 766 and 773–775, especially
Proposition 6.7. The separation criterion is an internal deduction.

Let $R$ be a `Dihedral.PacketTest` on a connected reductive group. Assume
that the designated central subgroup is trivial, that the twist and the
local symmetries act as the identity, and that each given irreducible action
preserves the inner product. Write $D$ for pairwise inequivalence of the
Hilbert representations **at each place** among the labels at that place.

The statement assumes `HeckeSeparationStatement`, `HeckeNonzeroStatement`,
`HeckeLocalNonzeroStatement`, `HeckeCorrelationStatement`,
`HeckeLocalProductsStatement` and `DihedralInterpolationStatement`. It
deduces the following criteria.

* $D$ is equivalent to `R.Separates`, the existence for every local label
  of a local test whose traces are one at that label and zero at the others.
* If there is at least one tuple of labels, $D$ is also equivalent to the
  existence for each tuple $a$ of a family of local tests $h_v$ such that
  $$\prod_v \operatorname{tr}\pi_{v,b_v}(h_v)=\mathbf 1_{b=a}$$
  for every tuple $b$. The nonemptiness condition allows one to recover
  each local test by holding the other labels fixed. With an empty factor
  the product condition alone is vacuous.

These are criteria for the given local actions on the actual spaces of
slices. Neither the existence of a dihedral packet nor values of transferred
orbital integrals are asserted.
