# Temperedness after a change of twisted Levi coordinates

This proves `transported_mem_tempered` for the transport of
[fixed double cosets](GradedMackeyCells.md). The two equations defining the
transport, applied to the right action on each twisted origin, imply
$f(\alpha_L(m))a=a\alpha_N(f(m))$. Applying the ambient character to
the equation for the ordinary Levi gives $\omega_N(f(m))=\omega_L(m)$.
Consequently $\pi\circ f$ with operator $\pi(a)A$ satisfies the twisted
intertwining law. The positive invariant Hermitian form is unchanged because
$\pi(a)$ is unitary. Admissibility and finite length are preserved by pullback.

For a simple subquotient of the pulled back representation, pull the
subobject and quotient maps back along $f^{-1}$. The two pullbacks cancel,
so the resulting simple subquotient is tempered modulo center. Apply the
Haar independence and continuous group isomorphism lemmas for temperedness
modulo center to pull it back along $f$. This proves the condition for
every simple subquotient of `Transport.pair`. Finally the character
$\omega_M(x)$ is a scalar on the twisted trace. Linearity in the operator
and closure of the tempered span under scalars give the conclusion.
