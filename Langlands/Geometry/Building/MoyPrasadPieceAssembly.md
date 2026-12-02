# Quotient assembly from compatible pieces

`MoyPrasadPieceAssembly.exists_assembled_hom` formalizes the group and additive
quotient argument in the proof of Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 13.5.1 (1), printed pp. 475–476. The ordered products
and Lie lattice sums in that proof enter here as hypotheses on a family indexed
by `Fin n`. [Lean module](MoyPrasadPieceAssembly.lean)

## Construction and kernel

Let \(G_r,G_s\) be subgroups of a group and let \(A_r,A_s\) be additive subgroups
of an abelian group, not necessarily nested. The commutator bound \([G_r,G_r]\subseteq G_s\) makes
\(G_s\cap G_r\) normal in \(G_r\) and \(G_r/(G_s\cap G_r)\) commutative. The theorem
`exists_assembled_hom_of_commQuotient` carries out the construction for the
quotient homomorphism \(\pi\).

Write \(P_{t,j}\) for the group factors and \(L_{t,j}\) for the additive pieces
at \(t=r,s\). The supplied homomorphism \(\phi_j\) sends \(P_{r,j}\) onto
\(L_{r,j}/(L_{r,j}\cap L_{s,j})\) and has kernel \(P_{r,j}\cap P_{s,j}\).
The inclusions of the additive pieces into \(A_r\) and \(A_s\) induce
maps \(\iota_j\) from the piece quotients to \(A_r/(A_r\cap A_s)\).
On the dependent product of the \(P_{r,j}\), the proof defines two
homomorphisms

\[
  \Theta(p)=\prod_j\pi(p_j), \qquad
  \Lambda(p)=\sum_j\iota_j(\phi_j(p_j)).
\]

The commutativity of the target of \(\Theta\) makes its value the class
of the ordered product. The depth test for that product says that
\(\Theta(p)=1\) if and only if every \(p_j\) lies in \(P_{s,j}\). To test
\(\Lambda(p)=0\), choose representatives \(X_j\in L_{r,j}\). If their
sum lies in \(A_s\), express it as a sum of elements of \(L_{s,j}\).
Both families lie in the same ambient pieces \(W_j\), which are independent.
Subtracting the two sums shows that the representatives agree term by term.
This is `mem_piece_of_sum_mem`. It gives the same kernel for \(\Lambda\) as
for \(\Theta\).

For \(g\in G_r\), the ordered factorization supplies a tuple \(p\) with
\(\Theta(p)=\pi(g)\). The assembled homomorphism sends \(g\) to \(\Lambda(p)\).
Testing \(p q^{-1}\) in the two kernels proves independence of the choice of
tuple and hence multiplicativity. To lift a class in the target, express its
representative in \(A_r\) as a sum of elements of \(L_{r,j}\). Lift each
summand through the corresponding \(\phi_j\) and take the ordered product of
the lifts. The kernel is \(G_r\cap G_s\) by the two kernel tests.

## Compatibility

The proof first evaluates the assembled homomorphism on a tuple supported
in a single factor. If an endomorphism \(\rho_i\) sends each input factor
to a factor compatible with the image of its Lie representative under
\(\ell_i\), multiplicativity then gives the image of \(\rho_i(g)\) by summing
those output representatives. The output factors may change index.

Surjectivity of the piece homomorphisms and compatibility show that
\(\ell_i\) carries each \(L_{r,j}\) into \(A_r\), and hence preserves \(A_r\).
To handle a change of representative, decompose an element of \(A_r\cap A_s\)
into pieces from \(L_{r,j}\). Independence puts each summand in \(L_{s,j}\) too.
Compatibility at the identity of \(P_{r,j}\) shows that the image of each
such summand under \(\ell_i\) lies in \(A_s\). Therefore \(\ell_i\) preserves
the intersection, and the sum of the output representatives is the class
of \(\ell_i(X)\) for any representative \(X\) of the original value.
