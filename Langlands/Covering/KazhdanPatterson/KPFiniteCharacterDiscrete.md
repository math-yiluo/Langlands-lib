# Square integrability from a finite character comparison

`kpFiniteCharacterDiscrete` proves `KPFiniteCharacterDiscreteStatement`. Work over a characteristic-zero nonarchimedean local field, with the twisted Steinberg cocycles, Hilbert symbol or inverse, splitting data and faithful coefficient character of the statement. Let $\pi$ be an irreducible linear discrete series of positive rank and $(L_i)$ a finite family of genuine irreducible admissible representations of the cover. Suppose that for each $y$ with $y^n$ regular semisimple the distribution character values exist and satisfy

$$
\Delta(y^n)\sum_i\Theta_{L_i}(y^*)=
C\sum_{t^n=y^n}\Delta(t)\Theta_\pi(t)\varepsilon(\mathrm{ratio}(y,t)),
$$

where the ratio is `kpTwistedStarLiftRatio` and $C$ is independent of $y$. Then each $L_i$ having a unitary central character is square integrable modulo the center, for every Haar measure on the central quotient. The sum permits repeated representations.

This is the discrete-series argument of Flicker and Kazhdan, *Metaplectic correspondence*, §21, in the finite-family setting. The proof adapts the contraction argument of `kpJacquetStarFormula_of`. For a maximal standard Levi, take the first-block uniformizer $z$ and fix a tuple $x$ with blockwise regular semisimple $n$th powers. Both $z$ and $z^n$ are strictly contracting. By `kpLinearJacquetDecay` the normalized Jacquet values at $z^j t$ for block roots $t$ of $x^n$ have a common multiplier $u^j$ with $|u|<1$.

Apply the contracting Jacquet character formula simultaneously to all block roots on the linear side and to the finite family on the cover. The star translates by the powers of a single central lift in the covered Levi. Absorb the scalar $C$ times `kpCharacterLiftConstant` into the linear values to apply `JacquetStar.compare`. It cancels the half modulus and expresses the sum of normalized Jacquet values at the translated star as $u^j$ times a constant for all sufficiently large $j$. This gives `HasKPJacquetStarDecay` for every maximal shape. The conclusion follows from `kpJacquetStarDecay`.
