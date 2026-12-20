# The extension on the sorted and maximal inductions

AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, Theorem 6.5.1, Step 5, pp. 117–118, passes
from an isomorphism on the sorted inducing data to the paired extension on
the maximal induction. `ExtensionDescentStatement` states a conditional
form of the two squares used in this passage.

`ReorderModels` puts the sorted inductions and the inductions at $P_1$
in coordinates for one reordering lift. The Weyl-translated column uses
$\tau$ and the original column uses $\pi$. At zero the two isomorphisms
from the translated column to the original are induced by $\Phi$ and its
transport along the lift. The two reordering maps are specified separately.
The hypotheses on the closed Levi, convergent integrals and regular
continuations are those of `ReorderNaturalityStatement`.

`QuotientModels` describes evaluation at each $x\in G$ in the second
square. On the $P_1$ side the two slices take values in $S\otimes T$,
the tensor product of the GL and residual standard modules in the
application. Both quotient maps apply $q\otimes q_0$ to the corresponding
slice, yielding values in $U\otimes Z$. The isomorphism at $P_1$ acts on
slices by $A\otimes 1$. The maximal isomorphism acts on all translated
sections by $a\otimes 1$ in the value coordinates. The relation
$a q=q A$ on the GL factor then compares the two tensor products of
composites. The residual quotient $q_0$ can be nontrivial.

The conclusion `e.Natural` asserts commutativity of each square on
sections. This formulation separates the descent argument from the choice
of Whittaker normalization, the construction of the slices by induction in
stages and the identification of the paired action by Lemma 6.3.1. It
requires the individual arrow formulas and the GL descent relation as
hypotheses. This module states the implication without proving it.
