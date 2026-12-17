# Continuous Satake parameters with a rotating eigenvalue

`KPRotatingRoot μ d u` asks for a nonzero complex number $b$ and a nonzero real linear functional $L$ on a normed real vector space such that the multiset $u(x)$ contains

$$
b\exp(iL(x))
$$

almost everywhere on the nonzero locus of $d$. This is an internal criterion for the null sets in `KPDiffuseWordExpansion`. Its motivation is the variation of a block under imaginary unramified twists. No choice of an ordering of the whole Satake multiset is required.

`of_twist` applies to a positive-rank multiset $p$ whose roots $b$ contribute $(bq^{iL(x)})^k$ to $u(x)$, for $q>1$ and a positive integer $k$. Choose a root of $p$ and use the functional $k\log(q)L$, which is still nonzero. This includes the effect of taking a positive power after twisting.

`ae_ne` uses additive Haar measure on a locally compact real normed space with its Borel measurable structure. A fixed root $a$ can equal the rotating root only when $L(x)$ belongs to a countable set obtained from the imaginary parts of $\log(a/b)+2\pi i j$ for integers $j$. The functional $L$ is surjective. The Haar null-set equivalence `ae_comp_linearMap_mem_iff` therefore excludes that countable set almost everywhere. Apply this to each of the finitely many distinct roots of a proposed parameter to exclude the full parameter wherever the density is nonzero, up to a null set.

`KPDiffuseWordExpansion.of_series` assembles countably many integral expansions on possibly different parameter spaces. It pushes each measure to the corresponding summand of the dependent disjoint union and sums these measures. The summand maps are measurable embeddings, so absolute convergence gives integrability for the sum measure and the asserted formula for the integral. The single-place bounds must be uniform over summands for each generator.

`of_rotating_series` specializes this to Haar integrals with a rotating root in each summand at one common place. It assumes measurable and uniformly essentially bounded standard scalars at each place, integrability of the densities and summability of their $L^1$ norms, together with the integral formula for the word function. The scalar assumptions are per generator. Conjugation preserves them, and induction bounds each fixed word by a single constant. Multiplying the density estimates by that constant proves absolute convergence for the word. The result supplies the diffuse term used by `KPBlockWordExpansion.of_diffuse`. The spectral integral formula itself is an assumption.
