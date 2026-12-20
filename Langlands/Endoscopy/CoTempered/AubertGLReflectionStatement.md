# Reflection of the GL exponent under inverse transpose and field transport

`AubertLevi.GLReflectionStatement` isolates the GL calculation for the
application of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, Lemma C.2.3 in Lemma 7.2.3.

Let $E$ be a nonarchimedean local field with the specified local field data,
$n>0$, and $c$ a field automorphism continuous in both directions. On
$\mathrm{GL}_n(E)$ let `dualAction` be $a(g)={}^t c(g)^{-1}$, with $c$ acting
entrywise. The identity and quadratic conjugation are the cases of interest.

Let $\rho,\rho_0$ be smooth complex representations, with $\rho_0$ irreducible,
supercuspidal and unitarizable. Suppose
$\rho\simeq\rho_0\otimes|\det|_E^s$ in the sense of `IsDetTwist` for $s\in\mathbb R$.
Write $\tau=\rho\circ a$ and $\tau_0=\rho_0\circ a$. Then $\rho,\tau,\tau_0$
are irreducible supercuspidal, $\tau_0$ is unitarizable, and
$$
\tau\simeq \tau_0\otimes|\det|_E^{-s},\qquad
\tau\simeq \rho^\vee\circ c.
$$
Here $\rho^\vee$ is the smooth contragredient. The statement includes an
actual representation equivalence to its field pullback.

The reason for this formulation is that a determinant twist is trivial on
proper GL radicals, field automorphisms preserve the normalized absolute
value, and inverse transpose inverts the determinant. The final equivalence
is the GL Gelfand–Kazhdan identification pulled back along $c$. Identifying
the action of a particular longest representative is a separate geometric
input to the application.
