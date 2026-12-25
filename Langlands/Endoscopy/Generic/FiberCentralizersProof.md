# Identifying the twisted centralizer by test functions

`fiberCentralizers` proves `FiberCentralizersStatement`. The fiber formula of `TwistedFibers` is evaluated at two presentations of the same point of $G$.

**Transporters lie in the image.** The private lemma `transporter_mem` shows: if $m,n\in V$ and $x^{-1}\iota(m)\theta(x)=\iota(n)$, then $x$ lies in the image of $\iota$. Suppose not. The image is closed, so by `HarmonicAnalysis.exists_compact_clopen` there is a compact open neighborhood $U$ of $1$ with $xU$ disjoint from the image. Choose also a compact open neighborhood $W$ of $n$, and let $u$ and $b$ be the characteristic functions of $U$ and $W$. The fiber formula at $(x^{-1},m)$ computes $P(u,b)$ at $x^{-1}\iota(m)\theta(x)=\iota(n)$. Its integrand vanishes, since $x^{-1}\iota(j)\in U$ would put $\iota(j)$ in $xU$. The fiber formula at $(1,n)$ computes the same value as $\delta^{-1}\nu(K)$ for

$$K=\{j\in H:\iota(j)\in U,\ j^{-1}nj\in W\}.$$

This set is open and contains $1$. It is compact, as a closed subset of the inverse image of $U$, which is compact because $\iota$ is a closed embedding. Hence $\nu(K)$ is positive and finite, and $\delta\neq0$ gives a contradiction.

**Transporters.** Write $x=\iota(j)$. Since $\theta$ fixes the image of $\iota$, the equation becomes $\iota(j^{-1}mj)=\iota(n)$, and injectivity of $\iota$ gives $j^{-1}mj=n$. The converse is the same computation read backwards.

**Centralizers.** Setting $n=m$, the restriction of $\iota$ to the ordinary centralizer of $m$ lands in the twisted centralizer of $\iota(m)$ and is a bijection onto it. Its inverse is continuous because composing it with the embedding $\iota$ gives the continuous inclusion of the twisted centralizer in $G$. This gives the topological group isomorphism $a$ with $(a\,j)=\iota(j)$.

**Measures.** For a two-sided Haar measure $\mu_Z$ on the twisted centralizer, its image $\nu_C$ under $a^{-1}$ is a two-sided Haar measure, and $a$ maps $\nu_C$ back to $\mu_Z$, so $a$ is measure preserving. The ordinary centralizer is closed, as the set where the continuous map $j\mapsto j^{-1}mj$ equals $m$; it is locally compact and second countable. Second countability makes the locally finite Haar measures $\nu$ and $\nu_C$ regular, so `QuotientIntegration.compatibleMeasureExists` supplies a compatible quotient measure. Together with the two invariances of $\nu_C$ this is `IsCentralizerNormalized`.
