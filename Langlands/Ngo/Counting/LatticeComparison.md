# Equality over large extensions determines the base count

`LatticeComparisonStatement` is a scheme version of Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Corollary 8.1.14, pp. 140–141.
It gives equality in every positive degree, including the conclusion
over the base field in the corollary.

Take two actions of commutative group schemes on schemes over the same
finite field \(k\), all locally of finite type. For each action the
geometric component group is finitely generated and geometric stabilizers
are quasi-compact. `HasFiniteLatticeQuotients` records the existence of
a discrete torsion-free subgroup with represented finite-type fppf
quotients of both the group and the space. This implements Hypothesis
8.1.9 on p. 138 with separatedness of the space quotient added for the
compact supports construction.

The assertion includes finiteness of both geometric twist groupoids in
every positive degree. For a prime \(\ell\) invertible in \(k\), take
coefficients in a field identified with \(\overline{\mathbf Q}_\ell\).
Choose any two finite-order characters of the respective groups of
geometric points, each invariant under geometric Frobenius. Write
\(A_n\) and \(A'_n\) for the two `degreeMass` values. Each is the
weighted sum over degree \(n\) twists, with automorphism denominators,
multiplied by the order of the corresponding fixed neutral kernel.
The implication is
\[
 (\forall n>0,\ n\ge N \Rightarrow A_n=A'_n)
 \quad\Longrightarrow\quad
 (\forall n>0,\ A_n=A'_n).
\]

To derive this form, factor each character through Frobenius coinvariants
and restrict it to the torsion subgroup there. The component lattice
criterion of `LatticeGroupStatement` and refinement in `LatticeChoiceStatement`
allow the initial lattice on each side to be intersected with the character
kernel. The new space quotient remains separated. `DegreeLatticeStatement`
then expresses each sequence as the alternating traces of powers of a fixed
family of linear automorphisms, transported by the coefficient isomorphism.
Finite dimension and vanishing outside finitely many degrees in
`GeometricCompactStatement` pass to character spaces. Thus the two sums
can be indexed by separate finite sets, and `PowerTraceEqualityStatement`
applies starting at \(\max(1,N)\).
