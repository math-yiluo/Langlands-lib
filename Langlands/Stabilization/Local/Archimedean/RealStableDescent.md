# Descent of the three real stable theta rows

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, IX.7.3, pp. 1105–1107, proves the proposition of IX.6.1 and the lemma of IX.6.4 by combining two comparisons with the stable height formula. `RealStableDescentStatement` formulates the spectral part of this implication at a fixed node $G$ of a `StableSystem` in the quasi-split inner setting. The ordinary rows $c,b,q$ stand respectively for compact theta, compact rational theta and rational theta. Apply `S.stableTheta` to each with the same bottom projection `pst`, obtaining $C,B',Q$. The conclusion gives `S.Descends` for each of these recursive subtractions, hence all three vanish on $K=\ker(S.\mathrm{proj}\ G)$.

The coefficient $σ$ is `stableSigma S D₀ ρ G` from IX.6.3. Here $D$ is the space of tempered distributions, $D_0$ its stable subspace, $L$ its elliptic subspace, and $U$ a common space of temperate multipliers. The second conclusion is
\[
 \sigma(\pi)\in\operatorname{im}(U\otimes D_0\to U\otimes D)\quad(\pi\in D_0).
\]
This uses the tempered target of IX.6.4, p. 1094. The elliptic subspace controls the earlier step where the input is elliptic. The last display of IX.7.3 uses elliptic notation even for the general tempered input.

The test spaces, rows, coefficient maps, spectral data and evaluations $Y(\pi,\nu,X)$ are parameters. The statement takes the Fourier comparison and its analytic and algebraic premises, the tempered stability criterion and the chamber cancellation statement as implications already available. It requires the following inputs.

* On $K$, $C=B'+Q$ as in IX.7.3 (2), and $C$ takes values in the supplied compact submodule. The compactness conclusion of `StableOrbitalComparisonStatement` has this form. Cuspidality of $Q,B'$ on $K$ encodes the use of VIII.2.3 and induction. The unshifted elliptic heights separate the supplied cuspidal submodule.
* Shifts have no effect on compact classes. The weights form a chamber partition and the chamber sum for $B'$ vanishes on sufficiently deep contours, as in IX.6.2. Only the pointwise version for unstable tests and stable elliptic inputs is needed.
* The unshifted heights of $Q$ satisfy the IX.6.3 formula with $σ$, the Levi constant term $R$, and the pairing $I$. For stable elliptic $\pi$, $σ(\pi)$ belongs to the image of $U\otimes L$, the elliptic case of IX.6.3 (1).
* For elliptic inputs, compact classes have entire height spectra. The spectra for $B'$ on unstable tests of bounded types have poles in a common finite arrangement for each bound. `EllipticTests` is imposed on $L$ with stable subspace $L\cap D_0$. It includes complex interpolation as used in IX.7.3 (5).
* Stable tempered distributions annihilate the constant terms of unstable tests. `UnstableInterpolation` on the tempered space requires only dense imaginary interpolation of functionals killing $D_0$.

These hypotheses separate the comparison, harmonic analysis and lower-rank inputs from the deduction of descent and coefficient stability. For the application to IX.6.5 the required descent of $C$ is the first conclusion here.
