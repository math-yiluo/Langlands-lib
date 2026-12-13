# Schwartz continuity of the constant term of the conjugation average

`Langlands.RealReductive.constantTermContinuity` proves
`ConstantTermContinuityStatement`. For a Schwartz function $f$ on ${}^0G$,
write $\bar f$ for its average under conjugation by $K$. For $m\in{}^0L$
and $Y$ in the split zero part, the normalized constant term is

$$
\phi_f(m,Y)=e^{-\rho(Y)}\int_N \bar f(nm\exp Y)\,dn.
$$

The proof applies `constantTermContinuityReduction` to two estimates.

* `conjugationAverageSchwartz` gives Schwartz membership of $\bar f$ and
  bounds each of its seminorms by a constant times a finite sum of
  seminorms of $f$. Compactness bounds the coefficients introduced by
  conjugating derivative directions, and conjugation by $K$ preserves
  the spherical function and Cartan length.
* `constantTermXiEstimate` gives integrability on $N$ of the ambient
  weight $\Xi_d(1+\sigma_G)^{-s}$ evaluated at $nm\exp Y$. For each
  $r\ge 0$ one can choose $s$ so that its integral multiplied by
  $e^{-\rho(Y)}$ is bounded uniformly by
  $C\Xi_{d_L}(m)(1+\sigma_L(m))^{-r}(1+\sigma_G(\exp Y))^{-r}$.

The reduction uses local domination to differentiate the integral in
exponential coordinates, giving joint smoothness. Each split derivative
in direction $v$ acts on the integrand by a right-invariant derivative
plus multiplication by $\rho(v)$. Transferring the Levi derivatives as
well lets the spherical estimate control each resulting integral. Its
Levi factor cancels the weight of the output Schwartz seminorm, leaving
rapid decay in $Y$. The averaging bound then expresses the estimate in
terms of finitely many seminorms of $f$, uniformly in $Y$. In particular
every split derivative slice is Schwartz on ${}^0L$.

The constant term and averaging follow N. R. Wallach, *Real Reductive
Groups I* (1988), 7.2.1, printed pp. 231–233, and 7.4.4 (1), printed
p. 245. The spherical estimate uses the normalization of the displayed
integral for Harish-Chandra, *Harmonic analysis on real reductive groups
I. The theory of the constant term* (1975), §10, Lemma 2, printed p. 130.
