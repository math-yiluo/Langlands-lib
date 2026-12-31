# Removing the truncation on compact elliptic kernels

`TraceCriterion.kernelExpansionReduction` proves `KernelExpansionReduction`. Assuming `TruncatedSpectralFormula` and `Induction` at the same representation universe, it obtains the exact `EllipticKernelExpansion`. The argument uses the first test $h$ in the conjugate-linear slot throughout.

## Detecting an eventual constant

`KernelSpectrum.HasSpectralLimit.eq_of_eventually` identifies the spectral value when the integral is eventually $C$ on every ray, for each lattice index. Fix one index and write $p,r$ for the polynomial and remaining terms. The function $(p-C)+r$ decays on every translated ray. Translation changes the offset, so each operator $D_{t,a}g(x)=g(x+t)-a g(x)$ preserves this decay. The operators commute and preserve the polynomial condition. Subtracting a constant from $p$ also preserves that condition, since one ordinary difference kills the constant.

The proof of `zero_of_decay_add` inducts on the list annihilating $r$. With the empty list only a decaying polynomial remains. Induction on the annihilating power in direction $v$ shows its ordinary difference in that direction vanishes. Invariance under translation by $v$ then makes its value at each offset the limit along the corresponding ray, hence zero. For a nonempty list, apply the first operator to both summands and use the shorter list. This gives $D_{t,a}(p-C)=0$ for $a\ne 1$. On a polynomial $q$ such an equation forces $q=0$. Indeed, induction on the annihilating power of $D_{t,1}$ first yields $D_{t,1}q=0$ by commutation. Thus $(1-a)q=0$. It follows that $p(0)=C$ for every index, so uniqueness of limits gives the desired spectral value.

## Vanishing under proper descent

Let $j$ be a proper twisted Levi chart and $U$ its unipotent radical. Suppose a conjugate by $k$ of $j(y)\cdot u$, with $u\in U$ acting on the right, lies in the regular elliptic locus. Its regular model gives semisimplicity. The closed geometric class and relative openness of rational classes give closedness of its rational twisted orbit by `isClosed_range_conj_of_geometricClass`.

Take the invariant cocharacter defining the chart. Its dynamic unipotent subgroup has rational points $U$. The chart criterion `mem_chart_iff` says the adjoint action at $j(y)$ fixes this cocharacter. Evaluating at a contracting unit and taking powers gives $g_n j(y)=j(y)\alpha(g_n)$ in ordinary group coordinates. Undo the conjugation by $k$, then conjugate by $g_n^{-1}$. The result is $j(y)\cdot(g_n u g_n^{-1})$, tending to $j(y)$ by `tendsto_cocharPoint_pow_conj`. Closedness puts $j(y)$ in the same orbit. Transporting ellipticity back along the inverse conjugation contradicts `LeviCoordinates.not_elliptic`.

Thus each integrand defining the normalized constant test of $h$ at a proper chart vanishes. Induction on the span defining `properTerms` gives $b(h)=0$ for every proper descent term.

## Quotient normalization and the cutoff

Write $A$ for the fixed center. It is closed, being the intersection of the center and the stabilizer of the twisted origin. Haar measure on $A$ is right invariant by centrality. The ambient Haar measure is right invariant by reductive unimodularity. The compatible measure existence theorem gives a quotient measure $d.\nu$ for $A\backslash G$, chosen before either test.

The spectral hypothesis supplies $S\le A$ with $S\backslash A$ compact and quotient measure $m.\nu$ on $S\backslash G$. The continuous relative quotient map at the identity has image the classes of $A$ in $S\backslash G$, hence this image is compact. `Kernel.measure_comparison` from `EllipticKernelProof` gives a positive real $c$ such that the projection sends $m.\nu$ to $c\,d.\nu$.

For compact joint kernel support, the projection of the closed support to $A\backslash G$ is compact. On its preimage the cutoff is eventually one along each ray. Everywhere else the inner integral is zero. Joint continuity from `Kernel.joint_continuous` gives strong measurability of the inner integral by integration in the second variable. The change of measure formula therefore identifies the eventual value with $c$ times the desired untruncated integral. The two helpers from `EllipticKernelProof` use neither the elliptic pairing nor the spectral expansion as a hypothesis.

## One family for every varying test

Choose the finite set of blocks supplied for $h$. Apply `Induction` at each block parameter to obtain one ambient representation whose trace identity holds for every $f$. The chart's `constantTest` evaluates to the required normalized constant term. The block decomposition and vanishing of proper descent leave precisely the induced trace times the conjugated weight evaluated on $h$.

`assemble` takes the disjoint union of the retained compact parameter spaces, equips it with the Borel structure, and sums the pushforwards of their measures under the summand inclusions. Multiply each conjugated weight by $c^{-1}$. For each $f$ the weighted trace on each summand equals $c^{-1}$ times the continuous block value. This proves continuity on the disjoint union and integrability on each compact summand with its finite measure. Finiteness of the index set gives integrability for the sum measure. Integrating by summands gives $c^{-1}$ times the spectral sum, including when the set is empty. For compact joint support this cancels the factor $c$ computed above. All choices of parameters, measures, weights and representations precede the choice of $f$.
