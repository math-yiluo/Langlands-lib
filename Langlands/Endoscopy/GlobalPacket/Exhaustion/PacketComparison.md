# A comparison on a discrete fibre from stabilized tensor identities

`SelectedCopies` indexes each restricted family of local occurrences whose
product pairing pulls back to the prescribed character $\epsilon$. It retains
one index per element of a finite copy type $C$. Distinct occurrences can
have the same representation label.

`PacketComparisonStatement` fixes a radius $t$ and a fibre $c$ of a map $q$
on automorphic classes. For every symmetric Hecke test it asserts that the
traces on these copies sum, in the unordered sense, to the trace of the
canonical compression to `D.parts q t c`. It also asserts a complex linear
isometric equivalence of that entire Hilbert space with the external Hilbert
sum of the selected spaces, intertwining every symmetric test.

The comparison is conditional on the stated trace and equivalence principles,
packet projection and Hecke separation theorems. It uses a counted discrete
spectrum, compatibility and coverage data at the levels, ordinary Levi data
with trivial real parameter space, the two expansions and the class identity.
On a spanning set each test must lift to a level with the radius identity and
have matching tests on the endoscopic side. The weighted endoscopic component
must equal the projected product of local character sums **plus** the proper
Levi remainder defined from that level. The latter term is specified
independently by `HeckeLevi.remainder`. A unique unramified occurrence with
trivial pairing is required off the finite set of each product. The given
occurrence traces factor on the product and vanish for ramification outside it.

The hypotheses also supply integrated test actions on the occurrence spaces,
isometric group actions, simultaneous representatives for products and
adjoints, and symmetric tests approximating local probability kernels in
$L^1$ with arbitrarily large place sets. The statement does not construct
these actions, identify the global parameters or derive the stabilized
identity. It gives a comparison for the specified algebra of symmetric tests.

This is an internal reduction motivated by Arthur, *The Endoscopic
Classification of Representations*, §1.5, pp. 45–46, Theorem 1.5.2 and
(1.5.3)–(1.5.5), and Mok, arXiv:1206.0882v5, pp. 34–35, Theorem 2.5.2 and
(2.5.1)–(2.5.8). The input data determine the pairing, character, symmetry
and copy count for an application to either decomposition.
