# Unitary induction in one compact picture

Let $G$ be a second countable locally compact Hausdorff unimodular group with $G=PK$, where $P$ is closed and $K$ is compact. Fix a Haar measure $\nu$ on $K$ and a continuous representation $\tau$ of $P\cap K$ on a complex Hilbert space $F$. The space `compactInductionSpace` is the closure in $L^2(K,F,\nu)$ of the continuous functions $w$ satisfying $w(mk)=\tau(m)w(k)$. The map `compactSectionVector` takes these sections to their $L^2$ classes, and has dense range by construction.

Suppose a jointly continuous action $\pi$ of $P$ agrees with $\tau$ on $P\cap K$ and satisfies
$$
\|\pi(p)v\|^2=\Delta_P(p)\|v\|^2
$$
with the modular character convention of `Measure.modularCharacter`. Then `exists_compactInductionAction` supplies a jointly continuous, inner-product-preserving action $\sigma$ of $G$ on this fixed space. Each compact section $w$ extends to a continuous $f$ on $G$ with $f(pg)=\pi(p)f(g)$, and for every $g$, the vector $\sigma(g)[w]$ is represented almost everywhere by $k\mapsto f(kg)$. The same space and the same compact section vectors therefore work for all inducing actions satisfying these conditions with the given $\tau$.

The proof uses `coindRestrictCompactEquiv` to identify the full sections with the compact ones. The nonnegative function $\|f\|^2$ has modular covariance on the left. Applying `lintegral_compact_mul_right_of_modularCovariance` and the unimodularity of $G$ shows that right translation preserves the squared integral over $K$. The $L^2$ norm formula gives the required isometry on the dense image. Right translation acts continuously on each full section by continuity of $(g,x)\mapsto f(xg)$. The extension `sectionAction` now gives the action and the formulas on compact vectors.
