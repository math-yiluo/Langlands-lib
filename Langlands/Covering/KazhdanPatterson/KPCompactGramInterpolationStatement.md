# Interpolation of finitely many mixed pairings

`KPCompactGramInterpolationStatement` concerns a compact second countable Hausdorff group $K$ with Haar probability measure $m$. On a Hausdorff space $X$ with finite Borel measure $\mu$ inner regular by compact sets, take a jointly continuous family $r_k:X\to X$ of measure-preserving maps with $r_1$ the identity. For a continuous complex weight $a$ write
$$
 A_a f(x)=\int_K a(k)f(r_k x)\,dm(k).
$$
For a finite family of pairs of square-integrable complex functions $f_i,g_i$, there are two continuous weights $a,b$, each with finite-dimensional left translate span, such that for every $i$
$$
 \int_X A_a f_i\,\overline{A_b g_i}\,d\mu=\int_X f_i\,\overline{g_i}\,d\mu.
$$
The same two weights work for all indices. They may depend on the given finite family.

This internal interpolation principle is motivated by applying `KPTruncationCompactAverageStatement` at a finite set of radii in `KPFiniteWeylApprox`. The uniform density of finite weights from `CompactRepresentativeWeightDensity` and the approximate averages in `ArchWeightApproximation` suggest that evaluation of finitely many continuous matrix coefficients can be reproduced exactly, since the image of a linear space in a finite-dimensional space is closed. The pointwise averages are related to Hilbert space integrals by `L2BochnerRepresentative`.
