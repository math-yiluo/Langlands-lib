# A regular test for the selected induction and the ordered product

`Langlands.Endoscopy.Tempered.selectedTensor` proves `SelectedTensorStatement`.
It uses the given splitting \(D\) of the source inductions both to index the
character expansion and to witness `TablePlace.SelectedTest`. The two
endoscopic factors retain their own Whittaker data throughout the proof.

## Isolating the regular orbits

The lemma `orbit_data` applies to each of the three germ models. By
`OrbitFiber`, the fiber \(N=f^{-1}(\{f(0)\})\) is a union of regular and
lower orbits. Continuity makes it closed. The quotient integral formulas
and the separation hypotheses let `quotientOrbits` identify the support of
each distribution with the closure of its orbit and prove invariance.

For `FiniteCone`, take the union of the two finite sets of representatives.
At each point choose one of the corresponding distributions. Its support
contains the orbit and lies in its closure. This construction allows several
lower indices to represent the same point. Together with invariance of the
map and the homogeneity laws of the germ model, this gives `InvariantFiber`.

At each regular representative, `quotientOrbits` also excludes the supports
of all other regular terms and all lower terms. On each endoscopic factor
these exclusions complete `Lattices` to `AtOrbit`. On the source,
`inducedOrbit` gives `Orbital` and `AtOrbit` at the chosen index \(a_0\).
It uses Whittaker heredity on the open cell to transport the multiplicity
bound from the Levi to the induction. Pullback along each splitting
projection injects the functionals on that occurrence into those on the
induction.

## Transfer and the test

The lemma `scaled_match` unpacks `TensorRows` and applies `tensorTransfer`
to the specified product rows \(M\), so the coset volume and Fourier integral
comparisons apply to the same rows. With the three invariant fibers, the
dimension and slice hypotheses, the common ray and the Weil normalizations,
this gives
\[
  \operatorname{fourierTransferFactor}(\psi,A.\beta,T.\mathrm{model}.\beta)
    \,\Delta(a_0)=1
\]
and transfer with Lie matching relation `LieMatches J M` for every sequence
of scales. Choose \(t_n=(c^2)^n\) in the unit group. Its image in the field
tends to zero by the common ray hypothesis.

At these scales `tensorRegular` gives the regular test and three linear
maps witnessing outer compatibility. The source map corresponds to the
source automorphism. Each target map acts by one factor's automorphism
with the identity on the other factor. The product Haar measure, tensor
character family, product subgroups and product Whittaker characters are
those of `TensorPackets.target`, so these witnesses give the required
`SelectedTest` with splitting \(D\).
