# Separating a regular elliptic region from the rest of the coset

Use the [negative coset coordinates](ProductRealRotationTraceCoset.md) $\delta(g)$ of a bicontinuous rotation model. Write $v(g)=V(\delta(g))$ for a proposed family of densities indexed by plane signs. Given a subset $S$ of the norm-one slice, `IsFactoredOn` asks for three properties almost everywhere for the restriction of the measure to $S$.

* Some complex chart over a real chart of signs $t(g)$ realizes $\delta(g)$ at the specified compact torus point $p(g)$.
* The eigenvalues of the corresponding array are distinct.
* The values $v(g)$ satisfy `Chamber.FactoredComparison` at those data.

The definition uses positive $m$. It imposes no separate measurability on the choice of signs or coordinates.

Assume `Chamber.StableSource`, orthogonal blocks, an ordered presentation and a bijective parametrization by support signs. On $S$, `recoverTrace_on` proves almost everywhere reconstruction of $v$ from its coefficients $b_X(g)=\mathrm{recoverTrace}(v(g),X)$ and the formula

$$
b_X(g)=c_X(g):=\mathrm{twistedValue}(t(g),C.\mathrm{shiftedWeight},p(g),X).
$$

For each sign, choose a section of the auxiliary signs. By `StableSource.factoredComparison_iff` the value is a related sum. The shifted weight vanishes on the distinguished plane, so `twistedComparison_twistedValue` identifies that sum with the alternating transform of $c$. Apply the [left inverse](ProductRealRotationTraceRecovery.md) to recover $c$ itself.

## A criterion on the whole component

Assume $S$ is measurable up to a null set, `IsFactoredOn` holds there, and take the Haar measure, positive system, compact Cartan, frame, stability, discrete matching and oriented spectrum hypotheses of `existsUnique_cosetDensity_iff`. Then `existsUnique_cosetDensity_region_iff` shows that unique realization by full orthogonal extensions on the fixed spaces, on every test and every sign, is equivalent to the conjunction below.

1. On the complement of $S$, the alternating transform of $b$ reconstructs $v$ almost everywhere.
2. Each $c_X$ is locally integrable for the measure restricted to $S$, and each $b_X$ is locally integrable for the measure restricted to its complement.
3. The functions of the smooth test $f$ given by
   $$
   \int_S f(g)c_X(g)\,d\mu(g)+\int_{S^c} f(g)b_X(g)\,d\mu(g)
   $$
   satisfy the [common test equations](ProductRealRotationTraceSlice.md) simultaneously.

All three conditions are required together. The proof restricts the reconstruction condition to the two sets and applies `recoverTrace_on`. Testing against smooth functions reduces the local integrability assertion to integrability over a union. Under this hypothesis the integral splits over $S$ and its complement, and the first integrand can be replaced almost everywhere by the explicit elliptic formula. The theorem allows contributions outside $S$ and makes no assertion of their vanishing.
