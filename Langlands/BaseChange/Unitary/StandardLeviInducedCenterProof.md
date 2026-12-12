# Induced centres of standard Levi subgroups

`Langlands.BaseChange.Unitary.PrincipalSeries.standardLeviInducedCenter` proves
[`StandardLeviInducedCenter`](StandardLeviInducedCenter.md). It constructs an
induced-torus structure on the full scheme-theoretic centre of the Levi.

The standard Levi model identifies the chosen maximal tori of the ambient group
and the Levi. The proof uses `centerInMaximalTorus` for both groups and identifies
the ambient representative with the given induced centre by uniqueness of the
represented subgroup. It chooses a common finite Galois splitting field \(E\)
for the torus \(T\) and the ambient centre \(Z_G\). The two centre maps remain
scheme-theoretic centres over \(E\), and their factorizations through \(T_E\) are
closed subgroup maps.

`standardLevi_root_spans` realizes the parabolic and its Levi as the dynamic
parabolic and centralizer of a cocharacter. The common maximal torus contains
the cocharacter, since the torus commutes with it and equals its own
centralizer. Over \(E\), the centralizer roots are precisely the ambient roots
with zero pairing with the cocharacter. The positive roots of the chosen Borel
have nonnegative pairing because the Borel lies in the parabolic. Expanding
positive roots in the simple roots shows that the Levi root lattice is spanned
over \(\mathbb Z\) by the simple roots with zero pairing. The ordinary Galois
action permutes the ambient simple roots because the Borel and torus are
defined over the base field.

`centerCharacterRestriction_ker` identifies the kernel of restriction from
\(X^*(T_E)\) to each centre's character group with the corresponding integral
root span \(N\). The roots restrict to zero by the split root-kernel theorem.
For the reverse inclusion, a test point of the diagonalizable group with
character group \(X^*(T_E)/N\) yields a torus point that kills every root, hence
lifts to the centre. A character vanishing on the centre therefore evaluates
trivially at every such test point, so its class in \(X^*(T_E)/N\) is zero.
Restriction is surjective by
`characterLattice.precompose_surjective_of_closedSubgroup_splitTorus` and is
equivariant by `characterLattice.galoisRepresentation_precompose`.

`extend_simple_roots` extends the basis of ambient simple roots to a Galois-
permuted basis of \(X^*(T_E)\). Take arbitrary lifts \(x_j\) of the permuted
basis of \(X^*(Z_{G,E})\). For each \(j\), the differences
\(g x_{g^{-1}j}-x_j\) lie in the ambient root lattice. Take their coordinatewise
maximum \(m_j\) in the simple-root basis, over the finite Galois group. Left
multiplication permutes the elements over which the maximum is taken, and the
Galois action permutes the simple-root coordinates. In the fibre over the
basis vector indexed by \(hj\), the new differences are the transforms by
\(h\) translated by \(h x_j-x_{hj}\). Thus \(h(x_j+m_j)=x_{hj}+m_{hj}\).
The corrected lifts and the simple roots give the claimed integral basis.

`quotient_permuted_basis` takes the images of the basis vectors outside the
selected Levi simple roots as a basis of \(X^*(Z_{L,E})\). Equivariance and the
description of the restriction kernel ensure that this basis is permuted.
The split diagonalizable model of \(Z_{L,E}\) and this finite character basis
identify it with a product of copies of \(\mathbb G_m\). Together the splitting
field and permuted basis witness `IsInducedTorus` for the Levi centre.

## Mathematical sources

- Borel–Tits, *Groupes réductifs* (1965), Theorem 4.15(b), printed pp. 90–91,
  describes rational Levi subgroups as centralizers of split tori and compares
  their roots with the ambient roots vanishing on the torus.
- Conrad–Gabber–Prasad, *Pseudo-reductive groups*, second edition (2015),
  Proposition 2.1.8(1)–(2), printed p. 53, gives the zero-weight centralizer and
  the dynamic semidirect product used in the cocharacter description.
- Conrad, *Reductive group schemes* (2014), Theorem 3.3.4 and its proof, printed
  pp. 98–99, identify the scheme-theoretic centre with the intersection of root
  kernels in the split case.
- Borel, *Linear Algebraic Groups*, second enlarged edition (1991), §8.5,
  printed p. 114, identifies a diagonalizable group with free character group
  of finite rank as a torus.
- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Definition 2.5.1,
  printed p. 86, gives the permutation-basis criterion for induced tori.
