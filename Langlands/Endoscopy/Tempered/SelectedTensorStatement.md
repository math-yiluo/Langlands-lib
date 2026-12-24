# Regular tests from two endoscopic factors

`SelectedTensorStatement` supplies a conditional local input to
`SelectedSupportStatement`. It implements the passage from three Lie
algebra expansions to the comparison of the connected induction and the
ordered product in AGIKMS, Appendix D, §§D.2–D.5. The normalizations of the
regular coefficients and the Fourier factor enter separately.

## Packets and measures

At a `TablePlace` take a `SelectedSource` and a splitting of each of its
fixed inductions. Its character family indexes all occurrences in the
splittings. Use the Haar measure pulled back from the full group to the
identity component. Assume the open-cell hypotheses `InducedWhittaker.Cells`,
smooth pullback of the Levi representations and multiplicity one for every
nonzero Levi Whittaker space.

`TablePlace.TensorPackets` gives classical packets realizing the positive and
negative packets of the given split, charts for the two base data and
admissibility and irreducibility for each external product. Each factor has
its own finite index set of regular orbits. The strong generic packet
property is required for each indicated Whittaker datum in each factor.
`TensorPackets.target` takes the product of the two Haar measures, subgroups,
characters and trace pairings. The label at the identity has weight one,
and strong genericity passes to the product.

## Geometric and analytic inputs

Use a single unitary additive character \(\psi\). Specify germ models
\(A,B,C\) for the source occurrences and the two factors, with classified
invariant fibers, continuous actions commuting with field scalars and
symmetries for the three outer automorphisms. Require the Whittaker lattice
calculation at one source orbit \(a_0\) and `GermModel.Lattices` on both
factors at every regular orbit. The latter includes uniqueness up to scalar
of the functionals. The tensor expansion \(T\) uses the orthogonal sum form
and product measure. Assume the indicated local compactness, countability,
Haar regularity and right-invariance hypotheses.

`TablePlace.TensorRows` requires a family of source rows and two families
of factor rows with a common index. The target row at each index is the tensor
product of the factor rows. Assume the finite coset volume and Fourier
integral comparisons, the latter with multiplier \(\Delta(a_0)^{-1}\).
The differences between ambient and regular orbit dimensions must add.
In the specified charts the group orbital equations on sufficiently small
tests must imply `target.matchTest`. Along a common contracting square ray,
one distinguished triple of rows must dilate to other triples with the
source scalar equal to the product of the factor scalars. At that triple
require isolating regular slices with weights \(\Delta\) on the source and
unit weights on the factors.

## Conclusion

Assume the Kottwitz identities of `WeilData` for the same \(\psi\) and
\(\Delta(a_0)=(\Delta_w/\Delta_{\rm opp})\cdot 1\). Then
\[
  \operatorname{fourierTransferFactor}(\psi,A.\beta,T.\mathrm{model}.\beta)
  \,\Delta(a_0)=1.
\]
There is a `SelectedTest` for this source and the constructed target,
including compatibility with the source automorphism and each factor
automorphism separately. The conclusion leaves the proportionality of the
group distributions to the weak relation.
