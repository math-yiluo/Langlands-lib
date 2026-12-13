# Compact averaging of the exceptional residue

`KPExceptionalResidueCompactAverage` concerns a positive rank and a compact subgroup
$B$ of the adelic cover projecting into the standard compact. Given the chamber
identity on the convergence set, scalar meromorphy on a common domain $U$ for
all sections, meromorphic factors $\Lambda_{ij}$ and the pointwise residue
limits defining $\theta$, it asserts continuity of $b\mapsto\theta(f)(gb)$
and the averaging formula

$$
\theta(A_a f)(g)=\int_B a(b)\theta(f)(gb)\,dm(b),\qquad
A_a f(x)=\int_B a(b)f(xb)\,dm(b).
$$

Here $m$ is any finite Borel measure and $a$ is continuous. The statement also
asserts that $A_a f$ is a section. It assumes the smoothness and differential
commutator data for the standard matrix realization used to construct the
fixed-level spaces. It does not assert existence of a residue.

## Proof

The construction of the section model and weak integral follows
`KPCompactAverageEisensteinEvaluation`. By `kpFixedLevelCompactOrbit`, the orbit
of $f$ lifts continuously to a single complete metrizable space of fixed-level
sections with a uniform growth bound. Its weighted weak integral represents
$A_a f$, as one sees by applying the continuous point evaluations. The chamber
identity and uniqueness of scalar meromorphic continuation give the right
translation formula for elements of $B$ throughout $U$.

At each $g$, `kpContinuedEisensteinEvaluation` gives a continuous linear
functional on this same space at each parameter in $U$. Multiply by the
reciprocal product of the $\Lambda_{ij}$ and extend by zero outside $U$.
The filter in `IsKPExceptionalResidue` is countably generated and nontrivial
by `neBot_nhdsWithin_kpExceptionalResidueDomain`, using density of $U$. The
normalized functionals converge pointwise along it. Mathlib's
`continuousLinearMapOfTendsto` applies Banach–Steinhaus to make the limit a
continuous linear functional. On the compact orbit this limit is
$\theta(f)(gb)$ by uniqueness of the residue limit. Composing with the
continuous orbit map gives the claimed continuity. Applying the same
functional to the weak integral proves the formula.
