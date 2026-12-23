# The negative Fourier frequency and the Tate gamma factor

AGIKMS v3, §2.7, Proposition 2.7.3 uses the Whittaker character
$\psi_F(-b)$ and the self-dual measure for the pinned split integral. This
module computes the scalar for the corresponding archimedean kernels in
the reduction of §2.6, pp. 52–53.

In `RealRoot` and `ComplexRoot`, let $d$ present the character $\chi$ of
$F^\times$ with exponent $v$ and set $u=s+v$. Write $a$ for the nonzero
additive character parameter and $c$ for the positive scale relative to the
standard self-dual measure (Lebesgue on the real line, twice Lebesgue on the
complex plane). Use $c^2=|a|$ over the reals and $c=\|a\|$ over the complex
numbers. The notation $|x|_F$ uses the squared norm over the complex field.

* `point` shows that $0<\Re u<1$ excludes the two pole sets in the definition
  of `GammaRegularPoint` by taking real parts.
* `kernel_character` expresses the kernel at $x\ne0$ as
  $\chi(x)|x|_F^{s-1}$ by adding exponents at a positive base.
* `densityAt` multiplies the dual Fourier density of `ArchimedeanTateDensity`
  at $-a$ by the scale $c$ of the intertwining integral. The scale of the
  outer Whittaker integral is common to the two sides.
* `gamma_density` proves $\gamma(s,\chi,\psi_a,c)\,\mathrm{densityAt}=1$
  at every regular point. For the dual kernel, evaluating at $-a$ gives
  $\chi(-1)^{-1}\chi(a)^{-1}|a|_F^{-s}$. Hence the scaled angular and power
  terms, including the power of $i$, give the reflected epsilon factor
  times $\chi(-1)^{-1}$. This cancels the value $\chi(-1)$ in
  `realCharacter_epsilon_product` or `complexCharacter_epsilon_product`.
  The two gamma quotients cancel by regularity.

The last identity is algebraic. Applications of the Fourier transform of a
translated difference still require the convergence bounds in
`ArchimedeanTateDensity`.
