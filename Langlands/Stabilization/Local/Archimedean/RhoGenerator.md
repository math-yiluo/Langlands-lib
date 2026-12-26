# The height formula for a generating character

`RhoGeneratorStatement` isolates the induction giving (1) from (2)–(5) in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.5.7, printed pp. 1075–1076 (PDF pp. 515–516). Fix the inducing Levi
and a tempered representation as in the proof of the lemma. The real inner
product space $E$ parametrizes its imaginary twists by
$\lambda=2\pi i\langle t,\cdot\rangle$. All integrals use the corresponding
Euclidean volumes. Write $H_X$ for `WeightedReal.heightCoefficient`.

The index $a$ ranges over ambient Levis above the inducing Levi. The order is
well founded and each strict lower interval is finite. At $a$, `T a` models
almost compact tests and `C a` the compact ones. On a compact test $f$ write
$I_a(f)$ for the inducing character evaluated on the constant term, $J_a(f)$
for the ordinary weighted character, and $P_{ab}(f)$ for the rational weighted
character of the representation induced to $b<a$. Write $\rho_a$ for the scalar
coefficient and $\Theta_a(f,X)$ for the height evaluation of rational theta.
The conclusion is
$$
\Theta_a(f,X)=H_X\big(\rho_a I_a(f)\big).
$$

The assumptions are stated at the level of these evaluations.

* The expansion of IX.5.4 (3), with the top term identified by the constant
  term identity, gives $J_a(f)=\rho_a I_a(f)+\sum_{b<a}\rho_bP_{ab}(f)$.
  The products on the right are integrable. Rapid decay suffices.
* The recursion (2) and ordinary Fourier equation (3) express $\Theta_a(f,X)$
  as $H_X(J_a(f))$ less the sum of $\Theta_b(\Phi_{ab}f,X)$ over $b<a$, where
  $\Phi_{ab}$ models the rational constant term. The latter tests may have
  noncompact support. A cutoff at the projected height produces a compact test
  with unchanged $\Theta_b$ at $X$.
* Split $E=K_b\oplus K_b^\perp$ into the relative and central parameters of
  $b$. The coefficient $\rho_b(\mu+\ell)$ equals $\rho_b(\mu)$ for
  $\mu\in K_b$ and $\ell\in K_b^\perp$. `centralHeightSlice` integrates over
  $\ell$ with phase $e^{-2\pi i\langle\ell,X\rangle}$ at fixed $\mu$.
  Assume that the slices of the constant term evaluation on the cut-off
  $\Phi_{ab}f$ agree with those of $P_{ab}(f)$. This is the equality for
  $B(\mu)$ between (4) and (5), from compatibility with induction, the
  normalized cutoff and the defining height equation for rational phi.

Orthogonal change of variables and Fubini turn the slice equality into the
full weighted height equality needed to cancel each lower term. The statement
does not construct the representation data or the cutoffs, or assume the full
weighted height identity for any lower Levi.
