# Restriction of normalized exponents to a standard Levi

Let \(P_I\subset P_Q\) be standard parabolics and write \(R=P_I\cap M_Q\)
for the intrinsic standard parabolic of \(M_Q\). The homomorphism
`intrinsicNestedParabolicHom` is the factorization of \(R\to M_Q\to G\)
through \(P_I\). On the Levi of \(R\) it is the intrinsic Levi isomorphism
followed by the inclusion into \(P_I\), as follows by cancellation of the closed
immersion \(P_I\to G\). This identifies the full positive split components
for purposes of restriction. In Lean, the split centre of the intrinsic Levi
factors through the split centre of the ambient inner Levi. Functoriality of
positive torus points under that factorization gives
`intrinsicNestedParabolicHom_positive`.

Rational characters of each parabolic restrict bijectively to its Levi.
The Levi isomorphism therefore makes restriction along \(R\to P_I\) bijective
on rational characters. Scalar extension gives `intrinsicNestedParameterEquiv`
and its real counterpart. Taking the real part of a complex parameter commutes
with restriction, so injectivity of the real equivalence gives the equivalence
of unitary labels.

Write \(a_Q(x)\) for the positive point of the outer relative split component
at coroot coordinate \(x\). The slice of \(f\) at \((x,k)\) has value
\(\delta_Q(a_Q(x)m)^{-1/2}f(a_Q(x)mk)\) at \(m\in M_Q(\mathbb A)\).
The outer split point commutes with \(M_Q\), and the half-modulus at a point
of \(R(\mathbb A)\) mapped into \(P_I(\mathbb A)\) is the product of its
outer and intrinsic half-moduli. These identities give
`normalizedRelativeLeviSlice_normalizedAction`. If \(f\) has normalized
parameter \(\lambda\), functoriality of the parameter power gives parameter
\(\lambda|_R\) for the intrinsic action. At each \(m\) its exponent polynomial
is the ambient polynomial composed with the real-linear map of logarithms and
multiplied by the fixed slice factor at \(m\). Both operations preserve the
degree bound.

`intrinsicParabolicExponentRestriction` proves the degree-bounded exponent
transfer and the criterion for unitary labels. The normalization is that of
Delorme, §3.3, (3.5)–(3.6). The translated slices occur in the inner pairings
in the calculation of \(J_Q\) in §7, p. 29. [Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107](https://doi.org/10.1016/j.aim.2023.109107).
