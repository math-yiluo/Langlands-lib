# Upper bounds on Jacobian multiplicities

Write \(S\) for the toral algebra. In a fixed lattice basis, transport the
ordinary partial derivatives of a polynomial back to \(S\). Let \(A\) have
as rows the resulting gradients of the chosen generators, and write \(L\)
for its row span. `rows_det` identifies its determinant with the coordinate
Jacobian after applying the coordinate isomorphism. By the polynomial chain
rule, gradients of invariant polynomials lie in \(L\). In particular \(L\)
contains all sums of gradients over the group, since an orbit sum is invariant.

If a prime ideal contains no root, the hypothesis on difference ideals implies
that its inertia group is trivial. The trace interpolation lemma then gives a
single element \(b\) outside this ideal such that \(b\) times each coordinate
gradient belongs to \(L\). Hence \(\det A\) divides a power of \(b\), so it
lies outside the prime. This is `regular`.

For a linear root \(a\), the inertia group modulo \((a)\) consists of the
identity and the reflection \(s\). Its order two is invertible. This time the
lemma gives \(b\notin(a)\) such that \(b\) times the gradients of \(a^2\)
and all \(x_j+s(x_j)\) belong to \(L\), with \(x_j\) the lattice coordinates.
Set \(r=b\,\nabla a\). The first gradient gives \(2ar\in L\). The reflection
formula gives \(2b e_j-c_jr\in L\), where \(c_j\) is the coroot pairing with
the corresponding basis element. The determinant lemma for one correction
direction shows that \(\det A\) divides \(2a(2b)^n\) in rank \(n\). Since
\(a\) is prime and divides neither two nor \(b\), its square cannot divide the
determinant. This is `simple`.
