# Compact weighted characters on one inducing family

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.3, pp. 938–941, define the compact weighted character
by (1) and use polynomiality in the imaginary parameter in the proof of
(ii). `Chamber.InducingFamily` isolates the data for this step, after
choosing an affine origin for the inducing Levi.

The inputs are a complex vector space of tests, a symmetric finite system
of roots and the real subspace `a`, a full height lattice `Λ` in `a`,
probability Haar measure `σ` on the imaginary torus, a chamber partition
`ω`, directions `w`, and deep shifts `ν`. The weighted character `J` on
the affine torus is supplied as a linear function of the test. It descends
after removing the affine exponential and has a common clearing denominator
with exponents on restricted coroot rays. These are assumptions on the
family. The module does not construct representations or prove rationality
of their weighted characters.

For a test $f$ and imaginary twist $\mu$, `compactJ` applies `chamberSum`
to the translate of $J(f)$ by $\mu$. In coordinates the formula is

$$
\sum_{x\in\Lambda}\sum_P \omega_P(x)
\int \frac{J(f)(\operatorname{translate}_{\mu}(z),1)}{z^x}
  \,d\sigma(t),\qquad z=\operatorname{contour}(\nu_P,t).
$$

`CompactCharacterStatement` asserts complex linearity in the test and a
finite expansion $\sum_x c_x\operatorname{phase}_x(\mu)$ in the twist.
The lattice points giving a nonzero summand in some chamber form a finite
set for any deep shifts with the indicated directions. Replacing the
shifts by any such choice preserves the value. If the original character
vanishes on the section at the origin off the polar divisor, the compact
character vanishes identically.

The last assertion gives a change of variables sufficient for comparing
two presentations. `Relabels` requires bijections on the lattice and
chambers preserving the weights and a measure-preserving measurable
equivalence of parameter spaces matching the stripped integrands for
every test. It implies equality of the two compact values. Verifying
these hypotheses for a particular Weyl action is a separate question.
