# Induction in archimedean block coordinates

`kpInfiniteBlockKernel` includes the kernel of all logarithmic block heights in the infinite general linear group. Write $s(t)$ for the smooth positive scalar section and $L$ for the standard infinite compact subgroup. For given Haar measures on the group and on $L$, `exists_kpInfiniteBlockCoordinates` normalizes Haar measure on the kernel so that

$$
(k,z,t)\longmapsto s(t)z k
$$

pushes forward the product with Euclidean volume to the given group measure. These same coordinates satisfy `KPSplitInductionCoordinates` for every smooth complex weight in $t$. This follows from `SplitCompactFactorization.exists_coordinates` and properness for `kpInfiniteBlockFactorization`, together with `smooth_kpInfiniteBlockSection`.

`HasKPInfiniteBlockOrbits` describes a compact picture on a total set at each frequency $\xi$. The map $J$ to $L^2(L,F)$ sends a vector to the restriction of a continuous function $f$ on the group. It sends each right translate of its level projection to the corresponding translated restriction, with equality almost everywhere for each translate separately. The transformation law is

$$
f(s(t)zk)=e^{-2\pi i\langle t,\xi\rangle}r(t)\sigma(z) f(k).
$$

`IsKPRapidAtLevel.of_infiniteBlocks` deduces rapid Hilbert–Schmidt decay for smooth compactly supported archimedean tests, assuming this model, unitarity at infinity, commutation at the given level, bounded recovery on fixed vectors, a smooth weight, and a strongly continuous isometric fibre action. It requires individual smoothing of the fibre action for Haar measure on the kernel, or finite-dimensional fibres.

Indeed, currying $(g,k)\mapsto f(kg)$ supplies continuous orbit representatives. In the integrated row formula the leading compact element cancels its inverse, leaving exactly the displayed transformation law. In finite dimension properness gives the compact preimage bound needed by `IsKPFibreSmoothing.of_finiteDimensional`. Applying `IsKPRapidAtLevel.of_split` finishes the proof. The result assumes a compact realization and does not construct the spectral decomposition.
