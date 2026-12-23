# Rational Lie classes under an isomorphism

This is an auxiliary change of coordinates for the stable orbits in
Halleck-Dubé, §16.1, pp. 149–151. It uses the transporter description
of rational classes in `GeometricLie`.

For an isomorphism $i:M\to N$ and rational Lie vectors $x,y$,
`GeometricLie.Correspond K i x y` means that some $a\in N(K)$ sends
$y$ to $di(x)$ by the adjoint action. Differentiation commutes with
extension of coefficients and with conjugation. Applying the inverse
isomorphism and taking the inverse transporter therefore gives the
symmetric correspondence.

When $K/F$ is Galois, a transporter $g$ from $x$ to a rational endpoint
$z$ gives a transporter $i(g)a$ from $y$ to $di(z)$. The latter point
is rational. Taking its class defines `Correspond.classMap`. Another
chosen representative of this class has endpoint conjugate to $di(z)$
by a rational point of $N$, as recorded by `Correspond.correction`.
Applying this fact in both directions gives a rational conjugation back
to the initial endpoint. Thus the reverse map is an inverse, yielding
`Correspond.equiv` without a finiteness or cardinality assumption on
the class sets.
