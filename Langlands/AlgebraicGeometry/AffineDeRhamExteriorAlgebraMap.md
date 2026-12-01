# Pullback of forms as a map of exterior algebras

For an algebra map \(g\colon A\to C\) over a commutative ring \(R\),
`exteriorAlgebraMap g` is the ring homomorphism
\(\bigwedge_A\Omega_{A/R}\to\bigwedge_C\Omega_{C/R}\) obtained from the
universal property of the exterior algebra: regard the target as an
\(A\)-algebra through \(g\), and extend the \(A\)-linear map
\(\omega\mapsto\iota(g_*\omega)\), whose values square to zero. It sends
\(\iota(\omega)\) to \(\iota(g_*\omega)\) and the scalar \(a\) to \(g(a)\),
hence a wedge product \(\omega_1\wedge\dots\wedge\omega_n\) to
\(g_*\omega_1\wedge\dots\wedge g_*\omega_n\).

`exteriorAlgebraMap_coe` shows that on homogeneous forms of degree \(n\)
it agrees with the pullback `mapExterior g n`. Both sides are additive and
compatible with scalars of \(A\), acting through \(g\) on the target, and they
agree on the spanning wedge products of one-forms. Consequently
`coe_mapExterior_of_coe_eq_mul` states that the pullback of a form of degree
\(p+q\) which is the product of forms of degrees \(p\) and \(q\) is the
product of the two pullbacks.
