# The determinant permutation on residual packet occurrences

AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Remark 1.6.2(1)–(2), pp. 22–23,
compares the full even orthogonal packet with the connected packet of
orbits. The choice of representative in the outer component matters for
the full pairing. `ResidualActionStatement` gives a conditional deduction
for a single such choice, motivated by the action on the residual factor
of the Levi in §1.10, p. 30, and §D.2, pp. 181–182.

Let \(D\) be the full component quotient, with determinant
\(\delta:D\to\mathbf Z/2\). The condition on the total element \(z\)
ensures that this determinant is defined. Assume the even orthogonal
row, regular Haar measure, a multiplicity-free packet, and a bijection
from its occurrences to the full character group of \(D\) by the pairing.
Use `Generic.ConnectedLabels` with its injective map onto the determinant
kernel and commuting restriction diagram. Require the connected
characters to distinguish connected indices.

Fix a character \(\chi\) of the full group equal to \(1\) on the open
identity subgroup and \(-1\) elsewhere. Assume stability under twisting
by \(\chi\). The fiber at the connected index of \(a\) consists exactly
of \(a\) and the class of \(\chi\otimes\pi_a\), which may coincide.
These labeling and fiber hypotheses are separate inputs. In particular,
the restriction diagram alone supplies no such bijectivity claim.

Then the full characters are independent, the test functions split over
components and the full determinant twist has a `PacketAction`. The
latter means that its permutation of occurrences multiplies the pairing
at a representative \(s\) by \((-1)^{\det s}\). Each member is
isomorphic to its own twist exactly when every \(s\) lies in the
determinant kernel.

Indeed multiplication of characters by \((-1)^\delta\) preserves their
restriction to the kernel, hence acts within the specified fibers. For
nonzero determinant it has no fixed character, so the other member of
the fiber must be the twist. For zero determinant the connected
restriction determines a full character, so the fiber is a singleton.
The permutation on all irreducible classes and its trace normalization
are the full-spectrum calculation of `ResidualSpectrumStatement`.
