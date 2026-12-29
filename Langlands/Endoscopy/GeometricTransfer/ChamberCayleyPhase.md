# Phase of the imaginary factors on a Cartan chamber

In the real chamber calculation of Mœglin–Waldspurger, vol. 1, I.5.2,
proof of (3), pp. 122–123, one works with a normalization adapted to root
walls. This auxiliary phase calculation uses the conventions of the
ordinary connected group invariant integral in `CartanImaginaryPhase`.

On the full rho cover write $x=(h,z)$ and let $P$ be the given positive
system, $I$ its subset of imaginary roots. `partialDenominator` is
$$
p(x)=z\prod_{\alpha\in I}(1-\xi_\alpha(h)^{-1}).
$$
It is continuous and nonzero on the imaginary-regular set. Assume that
some Cartan vector $X$ has $\operatorname{Re}\alpha(X)>0$ for all
$\alpha\in P\setminus I$. Then conjugation preserves $P\setminus I$.
The rho-cover equation rewrites $p(x)^2$ as the product of the root
characters on this complement times the factors
$\xi_\alpha(h)(1-\xi_\alpha(h)^{-1})^2$ for the imaginary roots.
Conjugation permutes the former factors and fixes each of the latter by
unitarity. Hence the square is real.

`exists_phase` shows that on each nonempty imaginary sector near zero in
translated exponential coordinates, $p/|p|$ is constant with fourth power
one. A small ball intersected with the sector is convex by the strict
linear inequalities defining the sector. This intersection is nonempty
by positive scaling, and lies in the imaginary-regular region by the
local root character formula. The continuous image in the finite set of
fourth roots of unity is therefore a singleton. No regularity condition
on the non-imaginary roots is needed for this constancy.
