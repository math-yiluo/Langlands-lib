# Classical parameters from ambient adjoint matrices

`ClassicalMatrixParameterStatement` constructs the local weight data for
the scalar calculation in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
Appendix A.6, proof of Lemma A.6.1, pp. 154–155. It is a sufficient
matrix criterion for the parameter part of the argument.

Fix a standard Levi $L$, a path $P$ of restricted weights, a group element
$w$, a continuous character $\eta$ of order dividing two and a dual torus
value $\tau$ on the absolute cocharacter lattice. Given a continuous
Weil–Deligne pair $A$, use a matrix embedding $R$ with standard
coordinate weights $\xi_i$. The space `fibre` at $\beta$ consists of
vectors whose matrices have entries only where the restriction of
$\xi_i-\xi_j$ to the split centre is $\beta$.

`ClassicalMatrix.Model` asks for three pieces of information.

* The ambient action satisfies `MatrixWeight.Adjoint` with the restricted
  coordinate weights. This includes conjugate transpose closure, the
  signed block condition for the group and the commutator formula for
  monodromy.
* A second representation on the same vector space acts trivially on
  $\ker\eta$ and preserves the fibres. On each returning fibre it has
  one of the split, unitary or even orthogonal models of
  `PinnedRootMatricesStatement`.
* In an injective matrix realization `read` adapted to the Levi factor,
  the action at $w$ is the diagram action at $w$ followed by conjugation
  by one upper triangular matrix $U$. Its diagonal is $\tau(\xi_i)$.
  Each returning fibre has a basis indexed by the positive absolute
  coroots restricting to its weight. The vector for $\alpha$ has entries
  in these coordinates only where $\xi_i-\xi_j=\alpha$.

For a p-adic pair over a field of the common closure, take the character
of the supplied splitting datum and require a trivial Levi diagram in the
split case. There is a `PadicClassical.Parameter` with this splitting,
with exactly the restricted pairs on the fibres, the restricted diagram
representations and torus value $\tau$.

For the archimedean construction start with an ordinary continuous
finite-dimensional representation, give it zero monodromy and trivial
covariance character, and use the same matrix conditions. This yields an
`ArchimedeanClassical.Parameter` with the underlying restricted
representations, restricted diagram representations and the same $\tau$.
The second assertion works for any group with a topology in the stated
universe. The construction presupposes the matrix data and leaves the
comparison of $\tau$ with the inducing central character separate.
