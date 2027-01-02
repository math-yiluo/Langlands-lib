# Weighted orbital sums on the geometric fibre of a z-extension

Consider a z-extension $Z\to H\to G$ over a number field $F$, with adelic projection $\pi$. Fix a semisimple $x\in H(F)$ whose image $y$ has connected reductive full centralizer. On each group use the locus of adelic points conjugate to the corresponding section over $\mathbb A_F\otimes_F\bar F$. Write $e$ for the bijection of ordinary adelic classes in the two loci induced by $\pi$.

Take ambient Haar measures and families `RegularOrbitalMeasures` with compatible quotient measures on these loci. Require transport of the lower centralizer measures under conjugation. The hypothesis `SameOrbitKernel` applies at all pairs $a,b$ with $\pi(a)=b$. For any open projection of the ambient groups with homomorphism $\pi$ and with the centralizer of $a$ equal to the inverse image of the centralizer of $b$, require `OpenProjection.SameKernel`. This means that both the ambient and the centralizer integration formulas at the pair use one measure on the kernel. The measure may depend on the pair. The centralizer identity from `ZAdelicFibreStatement` and openness of the adelic projection provide the open projection at each such pair.

`ZAdelicOrbitalStatement` compares the orbital integrals $A_c$ of $f\circ\pi$ and $B_b$ of $f$ for arbitrary $f:G(\mathbb A_F)\to\mathbb C$ and arbitrary representatives on the two sides. It asserts $A_c=B_{e(c)}$ and, for every complex weight $w$ on the lower classes,
$$
 \sum_c w(e(c)) A_c=\sum_b w(b) B_b.
$$
The functions being summed have finite support simultaneously. The integrals are Lean's total Bochner integrals and the sums use `finsum`. The comparison itself makes no integrability or finite support assertion for an arbitrary function.

This is an auxiliary step for the orbital sums of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §§9.1–9.2, pp. 391–392, using z-extensions as in Proposition 8.2. The quotient homeomorphism at an exact lift carries the orbital measure across by cancellation of the common kernel measure. Conjugacy invariance downstairs then permits arbitrary representatives. The weights here are transported by $e$. Identifying independently defined signs and comparing Tamagawa coefficients are separate questions.
