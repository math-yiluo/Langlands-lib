# Shifted Fourier coefficients for binomial denominators

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.2–3, printed pp. 936–940 (PDF pp. 376–380), specifies
the pole equations on p. 936, the integral and the choice of shift on
p. 938, and the chamber sum in (1) on p. 939. The finiteness argument
on p. 940 uses a shift going to infinity inside the dual chamber.
The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Normalization

Let $\Lambda$ be a full lattice in $V$. Write $z^a$ for `monomial a z`.
`contour ν` uses a lift $\mu$ of a class in `RealTorus Λ` and has coordinates
$z^a=\exp(\nu(a)+i\mu(a))$. The period subgroup makes these coordinates
independent of the lift. With Haar mass one as in VIII.1.2, `shifted` is
$$
 A_\nu(f,x)=\int_{V^*/\Lambda^\vee} f(z)z^{-x}\,d[\mu].
$$
In particular the real part of the exponent in the inverse factor is
$-\nu(x)$.

## Pole conditions and support

`ShiftedCoefficientStatement` gives a general analytic assertion for
the integral in VIII.1.3. Use a finite list of factors $z^a-c$, allowing
repetitions. A functional $w$ chooses a direction in the dual chamber.
For $c\ne0$, `DeepShift w ν` requires either
$$
 w(a)>0,\quad \exp(\nu(a))>|c|,
 \qquad\text{or}\qquad
 w(a)<0,\quad \exp(\nu(a))<|c|.
$$
When $c=0$ the factor is invertible everywhere on the complex torus.
These strict inequalities express how far the shift must go for the given
finite list of poles. In the coroot case the sign of $w(a)$ is prescribed
by the chamber. No assumption about the values of $f$ at poles is needed.

The statement asserts that the product does not vanish on the contour.
For $f$ whose product with the denominator agrees off its zeros with a
Laurent polynomial, `Controlled` asserts equality of the coefficients at
any two such shifts and finiteness of their nonzero support in every
half-space $w(x)\ge b$. The latter is a sufficient estimate for a weight
supported where $w$ is bounded below. It isolates the analytic part of
the finiteness argument from the choice of weights and the representation
theory of the weighted character.

Finally, for an affine function $\varphi$ with this denominator at a
fixed lattice point $y$, the integrals of `coefficient φ x` have the same
independence and finiteness as $x$ varies. The displacement in the ordinary
coefficient is $x-y$, since stripping at $x$ multiplies the coefficient at
$y$ by $z^{y-x}$. This is the affine convention of VIII.1.2, pp. 937–938.
