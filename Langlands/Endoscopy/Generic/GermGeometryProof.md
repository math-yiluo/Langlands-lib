# Germ comparison from a geometric fiber and orbital tests

`germGeometry` proves `GermGeometryStatement`. The two germ models,
the quotient integration formulas, the lattice conditions and the local
transfer calculations are inputs to this construction.

## From a fiber to distributions

For either model, `fiber_data` takes the fiber \(N=f^{-1}(\{f(0)\})\).
Continuity gives closedness, and the given orbit decomposition puts
every regular and lower orbit in \(N\). The theorem `quotientOrbits`
then supplies `GermModel.Orbital`, invariant regular measures and the
support and invariance of every term. Its exclusions of other supports
complete `GermModel.Lattices` to `GermModel.AtOrbit` at any index with
the prescribed lattice and multiplicity data.

The union of the two finite images of the representative maps is a
finite set \(S\) whose orbits exhaust \(N\). For each \(x\in S\) choose
one corresponding distribution from the expansion. This allows repeated
lower representatives. Its support equals the orbit closure, so it
contains the orbit and the distribution annihilates tests vanishing on
that closure by `support_subset_iff_mem_supportedOn`. Together with
invariance this gives `CharacterGerm.FiniteCone`. Invariance of the map
and the model's square homogeneities give `CharacterGerm.InvariantFiber`.

## Constructing the comparison

Use the source lattice data at the distinguished index and the target
lattice data at every regular index. On both sides use the same units
\(t_n=(c^2)^n\). Their values tend to zero by the given limit in the field.
Apply `Tempered.orbitalTransfer` with the two invariant fibers, the coset
volume and Fourier integral hypotheses, the dimension equations, the
orbital neighborhoods, the contraction conditions, the common ray and
the regular slices. For any pair of scaled charts this gives existence
of matching tests, eventual group matching, Fourier compatibility and
equality of the unweighted target regular sum with the source sum
weighted by \(\Delta\).

These facts supply the transfer field of `GermComparison` for
`LieMatches X Z`. Its remaining fields use the original models, the
chosen orbit, the source orbital family, the given Weil data and
Kottwitz condition, and the factor normalization at the chosen orbit.
The identifying equalities hold by reflexivity, including heterogeneous
reflexivity for the Weil data and Lie matching relation.
