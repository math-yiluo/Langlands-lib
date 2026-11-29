# The singleton Cartan transversal for a split maximal torus

Renard, *Représentations des groupes réductifs p-adiques*, French edition of
9 July 2026, V.3.23 (printed p. 117 / PDF p. 123) and V.5.1(4)
(printed p. 122 / PDF p. 128), uses a finite lattice transversal to pass
from the split torus's uniformizer subgroup to Cartan representatives.
The registered source is `renard-2026-representations-groupes-reductifs-padiques`,
SHA-256 `7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

If the apartment torus is a maximal torus, `maximalTorusCentralizer`
identifies its centralizer with the torus itself. The uniqueness of a
representing subgroup gives `splitCentralizerIso` between the actual
torus and the centralizer in the apartment data. Its forward map is
the given torus inclusion into the centralizer. Applying its inverse
to point representatives shows that the two valuation images agree.

The lattice quotient is then trivial, and the identity is dominant.
The published identity `C0Plus_eq_inter_dominant` gives the rectangular
condition for the singleton transversal \(\{1\}\). The last theorem
applies this choice to the actual diagonal torus of \(GL_N\), which is
a maximal torus at every matrix size over the field.
