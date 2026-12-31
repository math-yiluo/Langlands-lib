# Normalized twisted action on source Jacquet modules

`TraceImage.Separation.SourceJacquetAction` concerns a rational source
Levi $Q$ from $M$ to $N$ in characteristic zero. Write $U$ for its chart
radical, $i$ for the Levi inclusion, $z$ for the image of the Levi origin
and $r$ for the chart's positive square root of the modulus. Let $\pi$ be
a finite-length smooth complex representation of the ambient group and
$A$ a linear endomorphism satisfying the ambient twisted intertwining
law. No invertibility of $A$ is required.

On the quotient $q\colon V\to V_U$ by the actual radical relations, the
statement asks for an admissible finite-length Levi representation
$\sigma$ and an endomorphism $B$ satisfying

$$
\sigma(m)q(v)=\frac{r(1)}{r(m)}q(\pi(i(m))v),\qquad
Bq(v)=r(1)^{-1}q(\pi(z)Av).
$$

The required compatibility is
$\sigma(\alpha_N(m))B=\omega_N(m)B\sigma(m)$.
Length here is module length over the complex group algebra.

This internal formulation combines the finite-length question for the
ordinary Jacquet functor with the coordinate conventions of `SourceLevi`.
In `TwistedInduction` the scalar in the transformation law at zero
parameter is $r(m)/r(1)$. Normalized restriction uses its reciprocal.
At the new origin one must apply the action of $z$ before passing to
coinvariants and retain the inverse root at the origin. The two scalars
then multiply to $1/r(m)$ in the twisted action. The formulation keeps
the quotient map explicit so the two equations can be used directly in
trace calculations.
