# Orbit geometry of a product expansion

`TensorFiberStatement` concerns the endoscopic product in the regular
comparison of AGIKMS, arXiv:2410.13504v3, Appendix D.3, pp. 183–184.
It supplies the invariant fiber needed for orbital transfer and the
symmetries needed to average the two factors separately.

Fix two character germ models as in `TensorGermStatement`, with both
groups in the same universe, and any `TensorExpansion` of these models.
Assume the actions on the two Lie spaces are continuous and commute with
scalar multiplication. Suppose continuous invariant maps $f$ and $h$ into
finite coordinate spaces over the base field satisfy `InvariantFiber`
for the two expansions. In particular, the fibers over the values at zero
are closed unions of finitely many orbits, with invariant distributions
in the expansion supported on the respective orbit closures and having
each orbit in their support.

For the componentwise action, the theorem gives continuity, commutation
with scalars and `InvariantFiber` for the concatenation of $f$ and $h$.
It also gives `GermModel.Symmetry` for the product of any two group
automorphisms satisfying this condition individually. The symmetry
requires compatibility with the inverse charts near the identity and
preservation of the form and every regular orbital distribution.
