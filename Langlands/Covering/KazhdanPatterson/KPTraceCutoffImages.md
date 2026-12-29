# Cutoff integrals for proper homomorphisms with common image

Let $X,Y,Z$ be Hausdorff topological groups with their Borel structures, with $Z$ locally compact and second countable. Suppose proper homomorphisms $f:X\to Z$ and $g:Y\to Z$ have common image $S$. Let $\Lambda\subseteq X$ and $\Gamma\subseteq Y$ be discrete subgroups with common discrete image $R=f(\Lambda)=g(\Gamma)$. Assume $f|_\Lambda$ has kernel of order $q>0$ and $g|_\Gamma$ has trivial kernel.

Suppose Haar measures $\mu$ on $X$ and $\nu$ on $Y$ satisfy $g_*\nu=q^{-1}f_*\mu$. For continuous, compactly supported cutoffs $w$ and $v$ whose left translates by the respective subgroups sum to one, `KPTraceCutoffImagesStatement` gives
$$
\int_X w\,d\mu = \int_Y v\,d\nu.
$$
The two homomorphisms model powering on the linear centre and projection on the covering centre.

## Proof

The image $S$ is closed. Each $R$-orbit in $S$ meets the compact image of the support closure of $w$, because every $\Lambda$-orbit meets the support of $w$. Use `exists_kpTraceCutoff` to choose a cutoff $u$ for $R$ acting on $S$.

For a homomorphism with restricted kernel of order $q$, the pullback of $u$ divided by $q$ is a cutoff. Properness gives compact support. For the sum of translates, choose one lift of each element of $R$ and multiply it by all kernel elements. This gives a bijection from $R$ times the kernel to the original discrete subgroup. The series on $R$ is summable since its sum is one, and adjoining a finite factor preserves absolute summability. Summing first on that factor yields precisely the multiplicity $q$.

By `kpTraceCutoff.independent`, either cutoff can be replaced in the integral by this normalized pullback. The pushforward identity holds on $S$ since its inclusion in $Z$ is a measurable embedding. Thus integration of $u$ against the two pushforwards gives the claimed equality after the factor $q^{-1}$ on the linear side.
