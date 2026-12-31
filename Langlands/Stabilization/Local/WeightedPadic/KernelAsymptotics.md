# Spectral asymptotics for pairs of tests

`TraceCriterion.TruncatedSpectralFormula` is an internal sufficient form of the spectral calculation for the nonarchimedean twisted local trace formula. Its companion `KernelExpansionReduction` asks for the implication from this calculation and `Induction` to `EllipticKernelExpansion`. Both are propositions. The representation universe is the same throughout the implication.

## The truncated integral

Fix a characteristic-zero nonarchimedean local field, a source space $X$ and an admissible character. Write $G$ for the rational points and $A$ for `fixedCenter X`. The formula asks for a subgroup $S\le A$ with compact $S\backslash A$ and an orbit measure $m$ for $S$ compatible with the given ambient Haar measure. This allows a split central subgroup in the truncation. If $P:S\backslash G\to A\backslash G$ is the projection, `KernelSpectrum.truncated` is

$$
 J_k(x)=\int_{S\backslash G}\kappa_k(x,q)
     \left(\int_G K(h,f;Pq,y)\,dy\right)\,dm.\nu(q).
$$

Here $K$ is `ellipticKernel`, with $h$ conjugated and $f$ in the linear slot. The name of the kernel imposes no support restriction. The parameter $x$ lies in an additive abelian group $\Lambda$ with a chosen direction $v$. At every index $k$ and every offset $x$, the cutoff at $x+nv$ must eventually be identically one on the preimage of any given compact subset of $A\backslash G$. The definition uses Lean's total integrals. It imposes this exhaustion property and the asymptotic identity below without separately prescribing the regularity or shape of the cutoffs.

## Constant coefficient

`HasSpectralLimit v J z` asks, for each $k$, for functions $p_k,r_k$ of the parameter such that $J_k-p_k-r_k$ tends to zero along every ray $x+nv$ as $n$ tends to infinity. With $D_{t,a}g(x)=g(x+t)-a g(x)$ (`diff`), the two conditions are

* For each $t$, some power of $D_{t,1}$ annihilates $p_k$ (`PolynomialPart`).
* Some finite list of operators $D_{t,a}$ with $a\ne 1$ annihilates $r_k$ (`eliminate`, applied in list order).

Finally $p_k(0)$ must tend to $z$ as $k$ tends to infinity. This abstracts a polynomial plus polynomial-exponential expansion on each of a sequence of lattices. A nontrivial character has a shift on which its value differs from one. Taking that value as $a$ reduces the corresponding difference on the character times a polynomial to an ordinary polynomial difference times a scalar and the character. Repetition and commutation handle a finite sum. The conditions do not require finite order of the characters, or a specific embedding of the parameter group as a lattice.

## Descent and the spectral value

The formula asks for a family of `Block`s independent of both tests. Each has a compact Hausdorff parameter space with its Borel structure and a finite measure, a source Levi $L$ in $X$ with admissible character, and a family $\tau_t$ of `TemperedOmega` on that Levi. Its complex value $B_t(h,f)$ must be continuous in $t$ for each pair of tests. For each $t,f$ it must satisfy, simultaneously for all $h$,

$$
 B_t(h,f)=\overline{w_t(h)}\,\operatorname{tr}\tau_t(f_L)+\overline{b(h)}.
$$

Here $w_t$ is a distribution independent of $f$, $f_L$ is the chart's normalized constant test with the given character, and $b$ belongs to `properTerms X`. This submodule is spanned by distributions composed with constant tests to proper source Levis. The formula allows $b$ to depend on $t,f$. The continuous object is the whole value, with no separate continuity assumption on its factors.

For each $h$ a finite set of blocks must suffice for all $f$. Outside this set every value is zero, and the spectral limit of the truncated integral must equal the sum over the set of the integrals of the block values. `KernelExpansionReduction` singles out the ensuing specialization to elliptically supported $h$ and compact joint kernel support, with induction needed to pass from Levi traces to ambient traces.

## Origin and scope

The motivation is J.-L. Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §§3.1–3.2 (pp. 48–49) for the kernel and truncation, §§3.25–3.26 (p. 95) for spectral integration and limiting constant terms, and §§5.4(ii)–5.5 (pp. 125–127) for descent and elliptic specialization. We use the order of tests in §3.1. The formulation abstracts the refinement index, absorbs scalar coefficients into spectral weights, and retains only the effect of descent modulo first-slot proper constant terms. Realizing the spectral data in these source charts and representation types, obtaining finite support uniform in the second test and continuous block integrands, and verifying the asymptotic conditions and quotient normalizations are mathematical obligations of this formulation. These details are not asserted here as a literal transcription of a theorem in the paper.
