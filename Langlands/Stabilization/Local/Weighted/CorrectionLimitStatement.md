# Cancellation of the common singularity

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, printed pp. 195–196, compare two root products to
obtain the torus limit of the coefficients in (2). For a nonarchimedean
field of characteristic zero `CorrectionRegularity` gives a local
constancy statement for this part of the argument.

For each $n>0$ and $x$ sufficiently close to one,

$$
|x^n-x^{-n}|_F=|n|_F\,|x-x^{-1}|_F.
$$

The quotient given by the difference of powers is a Laurent polynomial
with value $n$ at one. Its absolute value is locally constant there.
The normalization is the residue-normalized one, so $|n|_F$ may be
strictly less than one.

Let $T$ consist of the nonzero restricted roots, partitioned into sets
of positive integer multiples of the indivisible roots. Assume that
their integer characters $\chi$ on the split torus are nonzero and
satisfy $\chi(n\alpha)=n\chi(\alpha)$ for $\alpha$ indivisible and
$n\alpha\in T$. Let the coefficient difference $d$ satisfy

$$
\sum_{n\ge1,\ n\alpha\in T}d(n\alpha)=0
$$

for every indivisible root. In the application $d$ is the modified
projected coefficient minus the original one, as in `comparisonFamily`.
The sum is the cancellation in `RhoProjectionLaws`.

The filter at one off the root walls is nontrivial. On this filter,
eventually for every chamber and all spectral parameters, the family with
bases $|\delta(t)-\delta(t)^{-1}|_F$ equals the family with bases
$|n|_F$ at $\delta=n\alpha$. Indeed the chamber contains each set of
positive multiples in full or misses it. The common logarithm for each
set has zero coefficient, including the common factor $1/2$ from the
spectral parameter. This gives equality of the `dPrime` functions and
hence of `comparisonPrime` for every $Q$. The assertion about the latter
is equality of regular limit expressions, separate from convergence in
the spectral parameter.
