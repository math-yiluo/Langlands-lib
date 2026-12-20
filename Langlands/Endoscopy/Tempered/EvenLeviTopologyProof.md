# Proof of the continuous Levi coordinates for even special orthogonal groups

The theorem `evenLeviTopologyStatement` proves `EvenLeviTopologyStatement`
(module `Langlands.Endoscopy.Tempered.EvenLeviTopologyStatement`): for a
finite extension \(F\) of \(\mathbb Q_p\), \(m\geq 0\) and
\(d\in F^\times\), every standard flag of `MatrixModel.points m d` without
a wing or with last cut \(l=m\) admits a block chart (`IsEvenBlockChart`),
and every flag with a split wing \(r\), \(r^2=d\), admits a wing chart
(`IsEvenWingChart`). Both are isomorphisms of topological groups onto the
Levi subgroup `M` of `standardParabolic F s` with its subspace topology,
with the matrix entries prescribed by `Cuts.blockAction` and
`Cuts.wingAction`. The residual binary case \(l=m\) is covered by the
block chart through the hypothesis `s.wing = none ∨ s.cuts.last = m`; the
two split wings are the two choices of `r`.

The proof has three steps: take the group isomorphisms already proved in
`Langlands.Endoscopy.Classical.EvenOrthogonalLeviProof`, show that they are
continuous by reading their matrix entries, and obtain continuity of the
inverses from the open mapping theorem for locally compact groups.

## Algebraic isomorphisms

`MatrixModel.blockLeviProductStatement` gives, for a flag `s` with
`s.wing = none ∨ s.cuts.last = m`, a group isomorphism
\(e_0\colon\) `s.cuts.Blocks F.Carrier × special (m - l) d` \(\to M\) whose
entry at \((\mathrm{coord}\,i, \mathrm{coord}\,j)\) is
`s.cuts.blockAction a h.val (Pi.single j 1) i`. Its residual factor is the
rational model `special (m - l) d`. The block chart precomposes \(e_0\)
with `MulEquiv.prodCongr (MulEquiv.refl _) (Comparison.specialEquiv _ d).symm`,
so that the residual factor becomes the matrix group `points (m - l) d`;
at a point `(a, Comparison.specialEquiv _ d h)` the two maps cancel and the
prescribed entry formula is the one of \(e_0\).

`MatrixModel.wingLeviProductStatement` gives, for cuts `c` and a square
root `r` of `d`, a group isomorphism
`c.finish.Blocks F.Carrier` \(\to M\) with entries
`c.wingAction r a (Pi.single j 1) i`; the wing chart uses it unchanged.

## Continuity of the charts

The group `M` is a subgroup of `points m d`, which is a subgroup of
\(\mathrm{GL}_{2m+2}(F)\) with the topology of units of the matrix ring.
`continuous_of_entries` shows that a group isomorphism \(e\) from a
topological group onto a subgroup of `points m d` is continuous as soon as
each entry \(x\mapsto e(x)_{\mathrm{coord}\,i,\,\mathrm{coord}\,j}\),
\(i,j\) in `Index m`, is continuous:

* every coordinate of `Coord m` has the form `coord m i`, since
  `Comparison.coordEquiv m` is a bijection, so the whole matrix of \(e(x)\)
  depends continuously on \(x\);
* the matrix of \(e(x)^{-1}\) is the matrix of \(e(x^{-1})\), the
  composite of the previous map with inversion in the source;
* a map into units is continuous when its values and the values of its
  inverse are (`Units.continuous_iff`), and maps into subtypes are
  continuous when their values are.

The prescribed entries are continuous in the coordinates:

* `continuous_pairedAction`: each entry of `Cuts.pairedAction d u v a x`
  is a finite sum of products of an entry of a block `a b` or of its
  inverse with constants, hence continuous in the blocks `a`. This covers
  `Cuts.wingAction` and the block part of `Cuts.blockAction`.
* `specialEquiv_symm_apply`: the rational model attached to a matrix
  \(g\in\) `points m d` acts on a vector \(w\) by
  \(i\mapsto \sum_k g_{\mathrm{coord}\,i,\,\mathrm{coord}\,k}\, w_k\). It
  follows from `Comparison.rep_apply` and `LinearMap.toMatrix'_mulVec`.
  Hence `continuous_specialEquiv_symm_apply`: these values are continuous
  in \(g\).
* The residual part of `Cuts.blockAction`, evaluated on a basis column, is
  a finite sum whose terms are either constant or a value of the rational
  model of the residual matrix on a fixed vector at a fixed coordinate,
  with the case distinction independent of the point. So it is continuous
  in the residual factor.

## Continuity of the inverses

`toContinuousMulEquiv` upgrades a continuous group isomorphism from a
σ-compact topological group onto `M` to an isomorphism of topological
groups. By Mathlib's open mapping theorem
`MonoidHom.isOpenMap_of_sigmaCompact`, a continuous surjective
homomorphism from a σ-compact group onto a Hausdorff Baire group is open,
and an open continuous bijection has a continuous inverse.

* The target is locally compact, hence Baire
  (`BaireSpace.of_t2Space_locallyCompactSpace`). `isClosed_leviSubgroup`
  shows that the Levi subgroup of the block shape of a monotone labelling
  is closed in \(\mathrm{GL}_N(F)\): by
  `SelfDualBlocks.mem_leviSubgroup_iff` it is the set of matrices whose
  entries between coordinates with different labels vanish. The Levi `M`
  is the preimage in `points m d` of its conjugate by `basis s` for the
  monotone labelling `SplitBC.cutLabel`, which is closed by
  `Aubert.General.isClosed_conjugateSubgroup` (`isClosed_levi`). The group
  `points m d` is locally compact, being closed in
  \(\mathrm{GL}_{2m+2}(F)\) (`isClosed_points`), so its closed subgroup
  `M` is locally compact (`locallyCompactSpace_levi`).
* The sources are σ-compact. \(\mathrm{GL}_n(F)\) is σ-compact
  (`LocalFieldTopology.generalLinear_sigmaCompactSpace`), so finite
  products of general linear groups are, and so is the closed subgroup
  `points (m - l) d` of \(\mathrm{GL}_{2(m-l)+2}(F)\) (`isClosed_points`).

`exists_blockChart` and `exists_wingChart` assemble these facts for the
two kinds of flag; `evenLeviTopologyStatement` combines them.
