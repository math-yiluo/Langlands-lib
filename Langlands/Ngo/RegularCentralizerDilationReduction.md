# From the comparison to dilation on the regular centralizer

`regularCentralizerDilation` proves `RegularCentralizerDilationStatement`
for a split pinned group with a given characteristic map and Kostant
section. It realizes the lift in Ngô §2.2.3, p. 31. For a comparison
$f:\chi^*J\to I$, the action on $J$ must cover dilation on the base,
act by homomorphisms on fibres and satisfy $f_{tx}(tj)=f_x(j)$ in $G$
for every test point $j$ over $\chi(x)$.

`regularCentralizerDilation` supplies `regularOrbit`, `characteristicDilation`
and `regularCentralizerComparison` to `regularCentralizerDilation_of_inputs`.

Use the canonical adjoint and dilation actions on the Lie algebra.
`lieSectionOrbit_properties` gives quasi-compactness and schematic
dominance of the orbit map. Smoothness gives flatness for the regular
centralizer and the multiplicative group. The two canonical actions
commute on all tests and the characteristic map is invariant under the
adjoint action. Thus `sectionScaling` applies to the conjugation-equivariant
extension provided by the comparison. It gives the unique action satisfying
the three compatibility conditions. Uniqueness of the extension itself follows
from the same comparison theorem.
