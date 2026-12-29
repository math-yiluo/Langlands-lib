# The spectral formulas for a single elliptic Levi datum

`RealFirstSpectrumStatement` treats Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, IX.6.11, pp. 1100–1101, formulas (1) and
(2) used in IX.7.5, p. 1111. In the quasisplit inner case one can work at a
single relevant elliptic datum $M'$ without embedding the space into a
K-space. In both parts `F.first` is the sum of stable maps on the transferred
tests, with `EndoscopicFamily.coeff` as in IX.6.6. The two parts use this
construction on different rows.

## Rational theta

For `RealFirstHeight`, use `FirstSpectrum` with $A_0$ the stable normalized
tempered subspace for $M'$ and `D` the ordinary tempered space for the Levi.
Assume `Stable` (the IX.6.4 tensor range condition), `Fourier` (the stable
IX.6.3 height formula), and `Matches` (compatibility of the character pairing
on transferred constant terms, including imaginary twists). The common
multiplier space `U` and temperate growth are inputs. The first coefficient is
\[
 \rho^E(\pi')=\sum_s i_s(1\otimes\operatorname{transfer})\sigma_s(\pi'),
\]
where `P.sigma` lifts the stable coefficients to $U\otimes A_0$.
Formula (1) is the equality of the height evaluation `P.Y` on the first
rational map and
\[
 \operatorname{heightCoefficient}
  (\operatorname{rhoPairing}(I,Rf,\rho^E(\pi')))(X).
\]
The twist pairing, Schwartz class and Fourier normalization are those of
`RhoSpectrum`, with `R` the constant term. If `rhoHeights` is injective,
IX.6.11(C) for a given ordinary coefficient $\rho$ is equivalent to this same
height formula with $\rho(\operatorname{transfer}\,\pi')$ on the right.
This criterion requires a comparison of the heights to deduce (C).

## Compact rational theta

For `RealFirstChambers`, take a proper Levi, `J` indexing the elliptic tests,
`Y` their shifted stable evaluations, and $\omega_P$ the chamber weights.
Assume the stable chamber cancellation on each ambient summand. Then (2) holds
for the first compact rational map $B^E$,
\[
 \sum_P \omega_P(X) Y(\pi',\nu_P,X)(B^E(f))=0.
\]
For each $\pi',f$ there is a real depth $b$ working for every $X$ and every
family satisfying $b<\langle\alpha,\nu_P\rangle$ for all $P$ and all
$\alpha\in P$ in `DeepContours`. Properness enters through the stable
cancellation hypothesis. No simultaneous uniformity in $\pi',f$ is assumed.
