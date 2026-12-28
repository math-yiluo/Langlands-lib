# One normalized integral per rational orbit

This is a derived refinement of the point tests used in induction
of geometric distributions. The source motivation is Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1, pp. 119–120 and the induced orbit expansion in II.1.7,
pp. 199–203.

## Changing the point

For a point $x$, the integral in `OrbitMeasure` uses a quotient of a
group $M$ identified with the acting group by $e$. Its character factor
at $m$ is $\omega(e(m))$ and the test is evaluated at $e(m)^{-1}x$.
At the point $gx$, `atTranslate` replaces $e$ by
$m\mapsto g e(m)g^{-1}$, keeps the quotient subgroup and measure, and
multiplies the scale by $\omega(g)^{-1}$.

The new integrand is the old one on the test pulled back by $g$. The
character is unchanged by conjugation. The transformation law on
the test quotient cancels the scale change, so both measures represent
the same distribution. Integrability transfers by the same pullback,
and the representation gives vanishing on the kernel. This proves
`hasValues_of_representatives` for arbitrary sets of values, even when
rescaling a value could take it out of the set.

## Concentration and proportionality

Assume a unitary character and a locally compact Hausdorff totally
disconnected label space. For a geometric distribution concentrated
on an invariant part $V$ of a class fiber, `span_of_representatives`
requires one selected point value per relevant orbit in $V$. At each
point in $V$ choose the translated measure from that representative.
Outside $V$ keep the original measures. Apply `span_of_concentrated`
to the resulting family. Its chosen values on $V$ are among the
original selected values, which gives the desired span inclusion.

A single point integral is concentrated on its orbit, since every
quotient parameter takes values there. For any two point measure
families and two relevant points on the same orbit, select the
singleton consisting of the second distribution. The first distribution
then belongs to its span. The support theorem for a represented point
integral puts the first point in the support of the pullback, excluding
the zero scalar. `proportional` proves the resulting equality up to a
complex unit, and `value_zero_iff` gives the equivalence of vanishing
on any particular test.
