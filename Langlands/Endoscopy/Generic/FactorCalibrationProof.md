# From three germ models to a connected comparison

`factorCalibration` proves [FactorCalibrationStatement](FactorCalibration.md).
It constructs a `ClassicalPacket.Comparison` for the chosen ordered split
using the regular orbit calculation of AGIKMS, Appendix D.3. The input
consists of `FactorCalibration` on the three coordinate systems and the
individual Whittaker multiplicity bounds. In particular, the proof keeps
the lattice, slice, transfer and normalization hypotheses of that statement.
It needs no assertion that a generic member exists on either factor.

## The three fibers

For each model, `fiber_data` takes the closed fiber $N=f^{-1}(\{f(0)\})$.
By the given decomposition, $N$ contains every regular and lower orbit.
Apply `quotientOrbits` to get orbitality, invariant regular measures and
the support and invariance of each distribution. For the finite cone,
take the union of the images of the two representative maps. For each
point in this finite set choose one corresponding distribution. Its
support is the orbit closure, so it annihilates tests vanishing there
and its support contains the orbit. The orbit decomposition and square
homogeneities now give `InvariantFiber`.

At a regular representative, `quotientOrbits` also excludes all other
supports. Together with the Whittaker lattices and the bound on each
space of functionals this gives `AtOrbit`. We use it at $a_0$ on the
source and at every regular index on each factor, with the Whittaker
datum assigned to that index.

## The scalar and the product rows

Choose the tensor expansion from `tensorCoefficient`. Its form is the
orthogonal sum of the two factor forms in product coordinates, so the
identity linear equivalence suffices in `whittakerRay`. This gives Weil
data satisfying the Kottwitz condition and transports the splitting
slices to source slices with coefficients

$$
  \Lambda'(a)=\epsilon\Lambda(a),\qquad
  \Lambda'(a_0)=\epsilon
$$

since $\Lambda(a_0)=1$. The same result identifies $\Lambda'(a_0)$ with
the normalized nilpotent factor.

Choose product rows by `tensorTransfer`, which identifies each row
distribution with the tensor of the corresponding factor distributions.
Use this equality and the product measure formula in `tensorCosets` to
obtain the volume and Gauss equations on product cosets. The scalar on
the source Gauss integrals is $\epsilon^{-1}=\Lambda'(a_0)^{-1}$, as
required. The two factor charts take zero to the identity, so
`tensorCharts` turns the given matching on factor neighborhoods into
matching on the product chart. These conditions, the dimension formulas,
the three invariant fibers, the common ray and the slices give transfer
on scaled charts by the second part of `tensorTransfer`.

## Independent averages

Use the sequence $t_n=(c^2)^n$ of units, whose values tend to zero by
hypothesis. Apply `tensorAveraging` with the two row transports. The
source involution acts in both transports, so its average is applied
twice and reduces to a single average. The two factor averages act
independently. For each group, `orbitSymmetry` uses the outer lift and
the invariant regular measures to prove symmetry of the germ model.
With these symmetries, the `AtOrbit` results and the averaged transfer,
`tensorComparison` gives the comparison, including the indicator formula
on pairs of regular indices and a realization of matching tests by
finite sums of tensors.
