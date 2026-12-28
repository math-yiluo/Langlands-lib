# A positive reference orbital integral

The comparison of derivatives across walls in Mœglin–Waldspurger, vol. 1,
I.5.2, proof of (3), pp. 122–123, motivates the following estimate for the
ordinary connected real group. It supplies a test for the segment argument
of `ChamberCayleyPole`.

For a Cayley wall `L` and a point $y$ on the transformed rho cover,
`L.Reference y F` means that for some $\delta>0$, at every regular $x$
sufficiently near $y$,
$$
  \delta |\Delta(x)| \le |F.\mathrm{extend}(x)|,
$$
where $\Delta$ is the Weyl denominator. The point $y$ itself can be singular.

## Construction

`exists_cutoff` chooses a smooth function with values in $[0,1]$ equal to one
near the projection $a$ of $y$ and supported in a compact neighborhood of $a$.
The mixed invariant derivatives have compact support, so the Schwartz
seminorms are finite. Regularity gives a test with a smooth extension on the
imaginary regular set.

By continuity of $(b,g)\mapsto g^{-1}bg$, one pair of neighborhoods of $a$
and the identity suffices to make the cutoff one on these conjugates. Shrink
the second neighborhood to a relatively compact open neighborhood and take
its image in the left quotient by the transformed Cartan. This image is open
and nonempty. Compatibility gives a quotient measure positive on open sets
and finite on compact sets. The mass of the image is thus a fixed positive
number. For $b$ in the Cartan near $a$, the orbital integrand descends to the
quotient, has nonnegative real part everywhere and equals one on the image.
`orbital_lower` bounds the norm of the convergent integral below by this mass
by first bounding its real part.

`exists_reference` applies this argument at regular points, using
`invariantIntegralRegularity` for convergence. The real-root sign has norm
one there. Multiplication by the denominator now gives the stated bound.

## Consequence for the jump scalar

Suppose one can choose a regular point `L.along t (r t)` on each sufficiently
short split segment, tending to $y$ as $t$ decreases to zero, with
$|\Delta|\ge\varepsilon t^n$ for a fixed $\varepsilon>0$.
`Factor.pole_of_denominator` multiplies this bound by $\delta$ and applies
`Factor.pole` to the reference test. Thus $t^n|c(t)|$ stays bounded for the
jump factor $c$.
