# Averaging a dilated adèle lattice sum

For a number field $F$, `exists_jordanAdeleHaar` constructs an additive Haar measure $\mu$ on $\mathbb A_F$ and a fundamental domain $D$ for $F$ of measure one. Start with a compact set meeting every additive class. Apply the measurable fundamental domain theorem of `LeftCosetHeightPeriodization` to the same group in multiplicative notation. The resulting domain has finite positive Haar measure by compact containment and countable covering, so rescaling gives the desired normalization.

For an idèle $t$ and a continuous compactly supported function $f$ into a real Banach space, `jordanLatticeSum` is
$$
P_t f(x)=\sum_{q\in F} f(t(q+x)).
$$
Only finitely many terms can be nonzero at any $x$ since the inverse image of the compact support under translation and dilation is compact and the principal adèles are closed and discrete.

`jordanLatticeSum_average` proves integrability on any additive fundamental domain $D$ and the identity
$$
|t|\int_D P_t f(x)\,d\mu(x)=\int_{\mathbb A_F} f(y)\,d\mu(y)
$$
for every additive Haar measure $\mu$. Unfolding the integral of the sum of the norms justifies exchanging sum and integral. Unfolding the sum then gives the integral of $f(tx)$. The Haar character computation in `AdelicDiagonalUnipotentModulus` identifies the change of variables factor with the full idèle norm. This gives the mean used to compare translated lattice sums near the Jordan truncation boundary.
