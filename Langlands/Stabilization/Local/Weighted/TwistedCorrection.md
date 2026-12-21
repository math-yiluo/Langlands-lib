# Twisted correction factors for a system of functions

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.9, pp. 209–211, (3) and the proof of (4), compares
two products attached to $\gamma=u\eta$. Take $B_\eta$ from a
system as in `IsSystemB`. In a compatible Euclidean realization use
`a` for $\mathfrak a_{\tilde M}$ and represent the roots on $A_{M_\eta}$
and their coefficient vectors in the ambient space `E`. Restriction
to `a` is orthogonal projection.

For `twistedCorrectionB`, take $T=\Sigma(A_{M_\eta},B_\eta)$ and
$\rho(\beta)=\rho^{G_\eta}(\beta,u,B_\eta)$ from `scaledRho`.
The ordinary inputs $U=\Sigma(A_{M_\eta})$ and $\tau$ come from
II.1.4 (`modifiedRho`). With `S` the positive set of a parabolic,
`centralizerPositive` retains those $\beta$ whose restriction lies
on a positive rational ray of a root in `S` restricted to `a`.
This uses the fact that the nonzero restrictions of the centralizer
roots lie on ambient restricted root rays. The positive scalars
$B_\eta^{-1}$ preserve these rays.

`centralizerProduct` uses `projectedRho` to sum the projections
of the $\rho(\beta)$ over the entire fibre over each nonzero
$\alpha$, as in (3). It takes the product once per **distinct**
positive restriction. In `twistedCorrectionB`, `χ α` gives the
rational coordinates of $\alpha$ in a basis of split characters.
The base of its factor is
$b_\alpha(t)=|\alpha(t)-\alpha(t)^{-1}|_F$ from `rationalBase`,
with residue normalization. The exponent at $\lambda=i\Lambda$ is
$i\Lambda(\sum_{\beta|_a=\alpha}\rho(\beta)|_a)/2$.
The value on the ordinary inputs uses the same formula with integral
characters, viewed as rational characters near one.

`twistedComparison` is the quotient in the proof of (4). Use it near
one on `offRationalWalls` for $T\cup U$. For a nonzero character $m$
put $d(m)=\sum_i|m_i|\in\mathbb Q_{>0}$, using the ordinary absolute
value on rational numbers. The choice is auxiliary, since
$d(qm)=q d(m)$ for $q>0$. Thus all characters on a positive rational
ray have a common normalized character $m/d(m)$. On that ray
`RationalCharacterLaws` separates the root base into the base for
the common character and the constant $|d(m)|_F$. When the sums of
the coefficients agree along the rays as in II.1.8(8), the common
terms cancel. `twistedComparisonAtOne` is the remaining quotient of
products with the constant bases. This describes the regular value
without evaluating any logarithm at a vanishing root base.
