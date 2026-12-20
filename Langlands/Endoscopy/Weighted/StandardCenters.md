# Centre products and finite intersections for standard induction

This construction derives the centre conditions for the ordinary and
endoscopic splitting in C. Halleck-Dubé, *The weighted fundamental lemma
for non-split groups*, arXiv:2611.26750v1, §16, using the lattice
comparison underlying Lemma 17.18.

`RootInduction.Cuts.centers_fixed` takes an interval of Levi sets for the
original action, invariant Levi directions at its bottom, a chamber for
the endoscopic Levi, and the identification of its flats with fixed flats
in an invariant metric. It proves `Cuts.Centers`, comprising the original
centre product and finite intersection conditions whenever the splitting
determinant is nonzero, and the required product condition for admitted
induced systems.

The action need not preserve the initially given base. A regular
perturbation of the Levi cut first produces a stable ambient chamber.
`CorootChamber.rootBase` uses the integral polarization identity to identify
the indecomposable positive roots with the indices of the indecomposable
positive coroots. This gives a base on the same datum, stable by the action
on simple coroots. `rebase` changes the base alone, preserving the metric,
root sets and actions.

`diagonal` uses the identity isogeny on this based presentation.
`PairedInterval.ofDirections` and `PairedInterval.realization` give a
presentation of the original centres in which the determinant condition
implies lattice complementarity. Separately, `Cuts.adapted` constructs
permutation bases for the actual twisted action on the induced systems.
`Cuts.centers_of_lattices` combines these results.
