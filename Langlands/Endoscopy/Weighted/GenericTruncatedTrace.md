# From generic truncations to a weighted trace

Fix a measured Levi block $B$ and a Levi $N$. `TruncationData` chooses a chamber $P$, a face $Q$ over $N$, a countable additive subgroup in the projected space and a fundamental domain $D$ of nonzero real volume. It also chooses a finite abelian group $S$, a class invariant $i$ and a character $\chi$ of $S$.

`Spectrum` uses the [Fourier equations](TwistedClassMass.md) at a parameter $\xi$ with the [truncated masses](TruncatedClassCount.md) of the block based at $P$. The inverse character factor removes the character already included in the density. `GenericSpectrum` requires these equations for almost every $\xi$ in $D$, with a distinguished coefficient $z$ satisfying a given condition $H$. The mass scale $b$, the real volume of $D$ and the group order satisfy $b/\operatorname{vol}(D)=c$ and $|S|=n$.

If $B$ has measurable differences, [basing the heights](BasedFaceHeights.md) gives a block with measurable absolute heights and unchanged values. When $H$ determines $z$ uniquely, `GenericSpectrum.count` substitutes that coefficient into the equations before applying the truncated count. The other Fourier coefficients can still vary with $\xi$.

In `GenericSpectrum.of_open`, $H$ is the existence of an [open perverse comparison](LeviPerverseComparison.md) with prescribed fine traces $f_j$ and exponents $e_j$ over a fixed field of size $q$. Every such realization gives the same sum. Thus
$$
  \frac{c q^r}{n} B(N) = \sum_j q^{e_j} f_j.
$$
This implication requires the generic spectra and open realizations as hypotheses. It does not assert their geometric existence.
