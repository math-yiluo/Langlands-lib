# Separating the local labels of a dihedral class

The split type (a) check in `DihedralComparisonStatement` compares
Arthur, *The Endoscopic Classification of Representations*, §3.3, p. 143,
(3.3.9)–(3.3.10), with Labesse and Langlands, *L-indistinguishability for
SL(2)*, §6, Proposition 6.7, pp. 774–775. To read a multiplicity on one
product test, the calculation uses a local test with trace one on a
chosen constituent and trace zero on the others. `DihedralInterpolationStatement`
gives an operator criterion for this step. This is a derived result
about the test spaces of `Dihedral.PacketTest`.

At each indicated place use the given left Haar measure and write
$T_a(p)=\int p(x)\pi_a(x)\,dx$ for the integrated action of a local test
on label $a$. The representations are irreducible by the packet test
data. Assume they preserve the inner product. Assume also
`TestAction.ClosedUnderProducts` at the place. For every local test $p$
and group element $g$ there must be a single local test $h$ satisfying

$$ T_a(h)=T_a(p)\pi_a(g)T_a(p)^* $$

for all labels at once. This is the operator identity suggested by
convolution with the point mass at $g$ between the test and its adjoint.
It is an explicit closure hypothesis on this family of test actions.

Under these hypotheses `PacketTest.Separates` holds if and only if, at
every indicated place, the labels give pairwise inequivalent continuous
Hilbert representations and each label admits some test with nonzero
operator. The latter test may depend on the label and has no prescribed
trace. Equivalence uses a complex continuous linear isomorphism
intertwining the actions. The argument uses unitary trace separation on
$T_a(p)^*T_a(p)$. It leaves the identification of a packet and verification
of closure for its local tests to the application. No global sign or
torus coefficient is changed.
