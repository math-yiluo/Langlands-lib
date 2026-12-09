# Integral Lang surjectivity for smooth affine groups

`langSurjective_integralPoints` proves
`LangSurjectiveIntegralPointsStatement`. If \(G\) is smooth and affine over
the integers of a nonarchimedean local field and its special fibre is
connected, each positive power of arithmetic Frobenius has a surjective
Lang map on \(G(\widehat{\mathcal O})\).

Let \(q\) be the order of the finite residue field and let \(\kappa\) be its
algebraic closure, realized as the residue field of \(\widehat{\mathcal O}\).
The proof base changes the special fibre to a degree \(m\) extension of the
finite residue field embedded in \(\kappa\). Geometric connectedness of the
original special fibre supplies connectedness after this base change.
Coefficient Frobenius to the power \(m\) reduces to the \(q^m\)-power map on
\(\kappa\), which is arithmetic Frobenius for the larger finite field.
`FiniteFieldTorsorPoint.exists_eq_inv_mul_frobenius` solves the equation on
the base-changed group. The affine point equivalences commute with this
coefficient map, so the solution gives the residue equation for \(G\).
This is the finite-field Lang theorem of S. Lang, *Algebraic groups over
finite fields*, Amer. J. Math. 78 (1956), printed p. 557, Corollary to
Theorem 1.

The coefficient action fixes the image of the base uniformizer and
commutes with residue reduction. The scalar difference is onto \(\kappa\)
by existence of a root of \(X^{q^m}-X-b\) for each \(b\in\kappa\).
`Lie.langSurjective_of_adic_principal` now lifts the residue solution through
the uniformizer powers using formal smoothness and the square-zero
reduction kernels. Completeness gives the solution on
\(G(\widehat{\mathcal O})\).

This is the smooth affine group assertion of item U4 of the unitary stable
base-change design. R. E. Kottwitz invokes Greenberg for the Lang maps on
hyperspecial stabilizers whose group scheme has connected special fibre in
*Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986),
§1, printed p. 240. In *Schemata Over Local Rings: II*, Ann. of Math. (2) 78
(1963), Proposition 3, printed pp. 264–265, Greenberg lifts solutions through
finite-level realizations.
