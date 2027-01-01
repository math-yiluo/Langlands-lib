# Scalar unfolding at the involution

This is the calculation in fundamental domain coordinates for the extension
$\mathbb G_m\to\mathrm{GL}_2\to\mathrm{PGL}_2$ in Mœglin–Waldspurger, vol. 2,
VII.1.11(1)–(3), pp. 770–771. It uses trivial central character and the
neutral orbital measures of vol. 1, I.2.4 (p. 34). The rational index and
unipotent volume of VI.2.3(7) are applied separately to these integrals.

## Which lifts occur

The field calculation identifies the stable rational projective orbit with
one rational orbit. Lift the conjugator and the remaining ambiguity is a
scalar $r\in\mathbb Q^\times$. The two matrices $rM$ and $-rM$ are conjugate
via the reflection. Determinants separate all other sign pairs. Thus each
lifted conjugacy class has one positive rational representative. The whole
commutant upstairs is the unit group of $\mathbb Q[M]$ after extension of
scalars. It is unchanged on multiplying $M$ by $r$.

For an integral conjugate with integral inverse, the determinant $r^2$ is a
unit. Conversely a unit $r$ already gives such a matrix. This accounts for
`Lifts S` when the outside scalar coordinates are units. The `integralAt`
test uses both the matrix and its inverse.

## Why the division occurs only once

Use the usual fundamental domain for $\mathbb Q^\times\backslash\mathbb A^\times$.
The real coordinate is positive and each finite coordinate is a unit.
Indeed, prime factorization cancels all finite valuations by a unique
positive rational, and then the sign is unique. Outside $S$ give the unit
groups mass one as in VI.1.1. The assertion includes existence and uniqueness
of the positive rational with the required finite norms for every tuple at
$S$ and with unit norms outside $S$.

`row` integrates the actual lift of the local test over the commutant quotient.
Left multiplication of quotient representatives by the reflection exchanges
the rows for $c$ and $-c$. It preserves the quotient measure. Conjugation on
the commutant is an involution, so its positive Haar modulus has square one,
and left Haar measure on the matrix group is unchanged. This explains why
one may use positive lifts in `fibreTerm`.

With $r$ fixed, scalar translation preserves Haar and the positive real
half-line. At the finite places the translated unit sets partition the full
product of scalar groups as $r$ varies. Summing the nonnegative integrals
therefore leaves the full finite integral and the positive real half of the
real integral. This gives the `HasSum` assertion with value
$\tfrac12\,\mathtt{unfolded}$. The factor comes from a single global sign,
even when there are many finite places. The statement concerns the explicit
coordinate sum. It does not assert a general idèle class integration theorem
or use a stable descent identity.
