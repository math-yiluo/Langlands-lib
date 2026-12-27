# Arthur's ordinary term at each spectral label

`ArthurComponentStatement` identifies the component of Arthur's
(3.1.1)–(3.1.2), *The Endoscopic Classification of Representations*,
§3.1, p. 124, with the ordinary specialization of the normalized MW
coefficient at height zero. It applies to every ordinary proper family
with its inducing data and finite enumerations. For every smooth
connected reductive group over a number field and choice of Euclidean
height coordinates, the second assertion supplies such a family with
a common Iwasawa decomposition. Neither assertion requires a trace
estimate on the entire spectrum of the group or its Levis.

## Grouping the weights

The normalization follows Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, X.5.1, pp. 1204–1206, with the
Weyl correction described in [ProperCoefficient](ProperCoefficient.md).
For each representative $M$ of a rational conjugacy class, write
$w(M)=|N_{G(F)}(M)/M(F)|$. Page 1205 prints $w(M)$ as a multiplier.
`NormalizedDiscrete.coefficient` and `ProperFamily.mwSum` both use
$w(M)^{-1}$. For $D(u)=|\det(1-u\mid\mathfrak a_M/\mathfrak a_G)|^{-1}$,
`leviWeylCount` and `properCoefficient` give
$$
  \frac{D(u)}{w(M)}
   =\operatorname{orbitSize}(M)\frac{|W_0^M|}{|W_0^G|}D(u).
$$
This groups the contributions of the semistandard Levis in Arthur's
sum. The ordinary central determinant is one.

## Operator order and separation

`GivesArthurComponent` concerns all levels, finite sets of places,
labels and families of restricted tests. Use the height-zero
`ordinaryDatum.normOneSlice`. For each regular pair, write $Q=uP$,
$T$ for translation from $P$ to $Q$ and $M_0=M_{P|Q}(0)$. The
selected compressions of $\rho_P(f)M_0T$ and $TM_0\rho_Q(f)$ are
trace class and their traces agree. The second order uses $Q$ as
the base parabolic in Arthur's formula. Consequently `arthurSum`
agrees with `orbitSum` and with the integral of `mwSum` for every
realizing transfer and standard return. The assertion includes
realization of the stated maps and integrability of the Fourier traces.

`DiscreteTermSeparation` expresses the coefficient as `arthurSum`
plus the trace of the canonical integrated action compressed to
`levelSelectedParts` with identity twist. This is a componentwise
assertion. Summation over infinitesimal characters at fixed radius
requires a separate argument.
