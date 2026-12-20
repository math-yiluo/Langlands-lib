# Separation by place in the regular split orbital integrals

Fix a compactly supported continuous test $u$ on the determinant norm-one group $N$ of $\mathrm{GL}_2$ and the translation $b$ of the cutoff. Let $Z$ be the diagonal subgroup of $N$. For an ordered pair $s$ of distinct rational eigenvalues, let $f_s$ be the restriction of $u$ to the diagonal orbit, viewed as a function on $Z\backslash N$. The integral `placeSplitOrbitIntegral` is
$$I_v(s)=\int_{Z\backslash N} w_{b,v}(q) f_s(q)\,d\nu_Z(q),$$
where $w_{b,v}$ is `placeSplitOrbitWeight`. The domain and test are global. Only the weight selects the place $v$.

For maximal compact Iwasawa data, `exists_placeSplitOrbitWeight_support` gives a finite set $V$ such that for every $s$, all $w_{b,v}$ with $v\notin V$ vanish on the support where $f_s$ is nonzero. Indeed the class support bound leaves finitely many pairs to consider. For each, `compact_splitOrbitTest` supplies a compact set of representatives covering that support. The image under `translatedBase` is compact, so uniform vanishing of the local weights applies. Taking the union of the exceptional places over the finitely many pairs proves the bound.

When $\nu_Z$ is finite on compact sets, continuity and compact support give integrability of each product. By `finite_placeSplitOrbitIntegral`, the full weighted orbital integral equals $\sum_{v\in V}I_v(s)$ for every $s$, and all terms outside $V$ are zero. The finite bound on pairs now permits interchanging the sums. With the compatible measures of `integral_kernel_regularSplit`, `integral_kernel_regularSplit_places` therefore expresses the truncated diagonal integral for all sufficiently large $R$ as `outsideSplitIntegral` plus
$$\frac{\text{splitDegreeFactor}}{2}\left(2R\sum_s I_0(s)-\sum_v\sum_s I_v(s)\right),$$
where $I_0$ denotes the unweighted orbital integral. The factor of one half accounts for the two orders of each pair.
