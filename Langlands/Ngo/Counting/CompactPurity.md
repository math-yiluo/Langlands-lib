# Purity for model Frobenius on compact cohomology

For a scheme $X$ separated and of finite type over a finite field $k$, a prime $\ell$ distinct from the characteristic and an isomorphism $j:\overline{\mathbb Q}_\ell\simeq\mathbb C$, the predicate `HasCompactWeights` asks that every eigenvalue $c$ of `compactFrobenius` in degree $i$ satisfy
\[
|j(c)|=(\#k)^{i/2}.
\]
This weight condition separates cohomological degrees in the comparison of graded traces over extensions in Ngô §§8.8.3–5.

Theorem `hasCompactWeights_of_smooth_proper` proves it when $X$ is proper and smooth of fixed relative dimension $d$ over $k$. There is no geometric connectedness hypothesis. Given a nonzero eigenvector for model Frobenius pullback, use `compactFrobenius_comparison` to carry it to compactly supported cohomology of the constant adic Weil sheaf. This preserves the eigenvalue. Properness gives a Frobenius equivariant equivalence with ordinary cohomology. The constant sheaf is lisse and punctually pure of weight zero, so `WeilSheaf.isPureOfWeightOver_cohomology_of_isLisse` gives the asserted weight $0+i=i$ there.
