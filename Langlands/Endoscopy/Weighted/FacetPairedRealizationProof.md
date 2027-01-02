# Paired realizations of parabolic cell targets

The theorem `Facet.pairedRealization` in
`Langlands.Endoscopy.Weighted.FacetPairedRealizationProof` proves
`Facet.PairedRealizationStatement` from `FacetCellCovering`. It pairs
representatives by transferring a split torus normalizer from the field
where the cell is given to the other field.

## The statement proved

Fix two nonarchimedean local fields `F`, `F'` with the same residue field, the
good characteristic bound, invariant frames, positions `v₀` and `v`, inherited
realizations `Y`, `Y₀` over `F` and `Y'`, `Y₀'` over `F'`, parabolics `J`, `J'`,
full fixers `U`, `U'` of `v` and inclusions `i : U.Inclusion U₀`,
`i' : U'.Inclusion U₀'`. Suppose `n`
realizes a cell target `c` through `i` (`c.Realizes i n`). The statement asks
for a single target `c'` realized through `i` by `m` over `F` and through `i'`
by `m'` over `F'`. It also asks for a Levi point `l` and a radical point `b`
of `J` satisfying
`Y.C.Carries c.target c'.target (rationalPoints.map J.l l * J.unipotent b)`.
The other half exchanges the fields.

A realization includes integrality and graded motions in the given chart
and in the enclosing chart. In particular `n` and `m` carry `v` to `c.target`
and `c'.target` respectively. By `Inherited.Parabolic.cell_eq_iff` the
condition on `l` and `b` is therefore equivalent to `J.cell U n = J.cell U m`.

The argument is motivated by Waldspurger, *Endoscopie et changement de
caractéristique : intégrales orbitales pondérées* (Ann. Inst. Fourier 59,
2009), §§3.8–3.11, pp. 1772–1775. Lemma 3.11 represents the cells
`Q_d n_F G_{d,v}` by lifts of a common set of indices. The comparison of
Lie grades in `CellTarget` is motivated by the Lie diagrams used in
§§5.3 and 6.9 (pp. 1788, 1805). See `FacetNormalizerTransfer` for the
scope of the chart formulation.

## The reduction `pairedRealization_of_transfer`

First apply `normalizerRealization` (module `FacetNormalizerRealizationProof`)
to `c.Realizes i n` and the parabolic `J`. It gives a replacement `c'`, a
realization `m` of `c'` through `i`, a proof of `Y.C.NormalizesSplitTorus m`,
and `l` and `b` carrying `c.target` to `c'.target`. The grade maps of `c'`
may differ from those of `c`.

Apply the transfer hypothesis `hT` from `F` to `F'` to this normalizer
realization. It gives `m'` with `c'.Realizes i' m'`, preserving the position
and both families of grade maps of `c'`. The normalizer condition on `m'`
is unnecessary for the conclusion. The witnesses `l` and `b` still compare
the original and replacement targets in `F`.

Starting instead with `c.Realizes i' n'`, the proof uses
`normalizerRealization` with `J'`, `U'`, `i'` and then `hT'` from `F'` to `F`.
It returns the two realizations in the same order as before, with the
parabolic witnesses now in `F'`.

## Transfer in both directions

For `pairedRealization`, apply `normalizerTransfer_of_pairedMotion`
from `FacetNormalizerMotion` to `normalizerPairedMotion` from
`FacetMotionAssembly`. The latter gives a single partner for the normalizer
in both charts. The reduction transfers integrality using the motion fixing
`v₀` and recovers the two grade maps from the comparisons of leading terms.
Thus it gives `NormalizerTransferStatement`. Use this argument twice in
`pairedRealization_of_transfer`, once with field universes `u, u'` and once
with `u', u`. This leaves the two field universes independent.
