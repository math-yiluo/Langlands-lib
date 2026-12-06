# Square-integrability from a bounded coefficient map

Let \(\rho\) be a unitary representation of a group \(G\) on a complex
Hilbert space \(E\), with continuous scalar matrix coefficients. Let \(\mu\)
be a measure invariant under left and right translations, and let
\(\mu^{\mathrm{inv}}\) be its pushforward under inversion. Multiplication and
inversion are measurable for the Borel structure on \(G\).

For \(x,y\in E\) write \(f_{x,y}(g)=\langle x,\rho(g)y\rangle\), with
the inner product linear in \(y\). The submodule
`boundedCoefficientVectors ρ μ` consists of vectors \(x\) for which
\(\|f_{x,y}\|_{L^2(\mu)}\le C_x\|y\|\) holds for every \(y\), for some
finite \(C_x\). It is invariant by left translation of the coefficients.
If \(\rho\) is topologically irreducible, any nonzero vector in this
submodule makes the submodule dense.

For \(x\) in the submodule, the coefficient map \(A_x:y\mapsto f_{x,y}\)
is a bounded linear map into \(L^2(\mu)\). It intertwines \(\rho\) with
right translation, which preserves the \(L^2\) inner product. Thus
\(A_x^*A_x\) commutes with \(\rho\).
`exists_eq_scalar_of_unitary_commute` makes this operator scalar, giving a
factor \(a_x\ge 0\) such that \(\|f_{x,y}\|_{L^2(\mu)}=a_x\|y\|\).

`memLp_coefficient_of_bounded` assumes a nonzero vector \(c\) with a
bounded coefficient map for each of \(\mu\) and \(\mu^{\mathrm{inv}}\).
Inversion and unitarity give
\(\|f_{x,c}\|_{L^2(\mu)}=\|f_{c,x}\|_{L^2(\mu^{\mathrm{inv}})}\).
The second bound on \(c\) therefore bounds \(a_x\) by a constant times
\(\|x\|\) on the dense submodule. To cover any \(x\), take a sequence
in the submodule converging to \(x\). The coefficients converge
pointwise and the sequence has bounded norms. Lower semicontinuity of
the \(L^2\) seminorm gives a finite seminorm for \(f_{x,y}\).
