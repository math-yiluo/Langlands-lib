# A square root determined by a phase logarithm

For the complex-unit part of the real Weil pairing in the setting of Mœglin–Waldspurger I.2.3, a square root of a torus point can be chosen compatibly with logarithms. The scalar formula in `polarLift` is
$$R(z,f)=\sqrt{|z|}\exp(\pi i f).$$
It is multiplicative in the pair, takes $(\bar z,-f)$ to the conjugate of $R(z,f)$ and squares to $z$ if $\exp(2\pi i f)$ is the phase of $z$. The square identity follows by multiplying the phase by the squared positive square root of the modulus.

For a point $a:M\to\mathbb C^\times$ and a real form $f$ on $M$, `halfPoint` applies this construction to each character. Adding an integral form $q$ to $f$ multiplies the result by the sign point $m\mapsto(-1)^{q(m)}$. Thus, for a finite free lattice $M$, contraction against $c:\mathbb C^\times\to\operatorname{Hom}(M^*,\mathbb C^\times)$ changes by $c(-1)(q)$, by the power rule from `KContraction`.
