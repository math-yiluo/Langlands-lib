# Square-integrability in an isotypic representation

Let \(j:A\to G\) be a continuous homomorphism whose image commutes with the
compact subgroup \(K\) of \(G\). Give \(A\) and \(K\) measurable spaces in
which open sets are measurable. Let \(\mu\) be a measure on \(A\) and let
\(\nu\) be a finite measure on \(K\) that is positive on nonempty open
sets. Let \(\pi\) be a jointly continuous Hilbert action of \(G\) that is
unitary on \(K\), and let \(\tau\) be a continuous irreducible unitary
matrix representation of \(K\) of size \(d\).

`IsotypicCoefficientSquareIntegrabilityStatement` compares coefficients of
the multiplicity action \(\pi_A\) on the space \(P\) of equivariant tuples
in `IsotypicMultiplicitySpace` with coefficients of \(\pi\) on coordinates
of these tuples. For \(x,y\in P\) and each \(i\in\operatorname{Fin}(d)\),
the function \(a\mapsto\langle x,\pi_A(a)y\rangle\) belongs to
\(L^2(\mu)\) if and only if
\((a,k)\mapsto\langle x_i,\pi(j(a)k)y_i\rangle\) belongs to
\(L^2(\mu\otimes\nu)\). Membership in \(L^2(\mu)\) also implies
membership in \(L^2(\mu\otimes\nu)\) for every coordinate pair \(x_l,y_m\).

The proof `isotypicCoefficientSquareIntegrability` expands the action of
\(k\) on \(y_m\) in the coordinates of \(y\). Schur orthogonality in
`natCast_mul_inner_apply` leaves only the summand with index \(l\) when the
result is paired with \(x_l\). The coefficient times \(d\) is therefore
\(\langle x,\pi_A(a)y\rangle\,\tau(k)_{lm}\). The integral of its squared
norm factors by Tonelli's theorem. The compact factor has a finite squared
integral by continuity and compactness. For \(l=m\) this integral is also
positive because the diagonal coefficient is \(1\) at the identity and
\(\nu\) gives positive measure to every nonempty open set. This permits
cancellation for the diagonal test.
