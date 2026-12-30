# Integral character tests over elliptic powers

`HasKPIntegralSpan U χ` says that the Schwartz–Bruhat functions supported
in $U$ lie in the complex span of functions supported there whose values
under every distribution $\chi_i$ are integers. In particular, `.detect`
shows that if another distribution has nonzero restriction to these tests,
there is a simultaneously integral test on which it is nonzero. Otherwise
its kernel would contain the entire span.

## From a coset period to integral tests

`HasKPCosetPeriod.mem_integral_span` uses a compact open $K$, an element
$g$ with $g^{-1}Kg\subseteq K$, and $g^m\in zK$ for $m>1$. The cosets
$g^k K$ must lie in $U$ whenever $(k,m)=1$. Each nonzero distribution in
the family must be the character of an admissible representation with the
same Haar measure $\mu$ and the same nonzero scalar $a$ acting at $z$.

Choose $w^m=a$ and put $b=\mu(K)$. The fixed-vector action $A$ of $g$
satisfies $A^m=a\,\mathrm{id}$ in each representation. Thus the character
value at $w^{-k} b^{-1}\mathbf{1}_{g^kK}$ is the trace of $(w^{-1}A)^k$,
by `HasKPCosetPeriod.character`. This gives `IsKPCyclotomicTrace` by
`.of_end`, with the empty sum for a zero distribution. Apply
`IsKPCyclotomicTrace.mem_integral_span` and use the support condition on
coprime powers. Undoing the nonzero scalar for $k=1$ gives the asserted
span membership for $\mathbf{1}_{gK}$.

## Application to the cover

`hasKPIntegralSpan_of_fixedCentre` concerns a local cover with splitting
data over a nonarchimedean local field of characteristic zero, of positive
matrix rank. Take $U$ to be `kpEllipticPowerLocus` and fix a character of
the full centre. The conclusion holds when every nonzero distribution in
the family is the character of an admissible representation with this
central character, using the given Haar measure. Indeed,
`kpEllipticPeriodSpan_eq` reduces the claim to the periodic coset tests
above with central $z$. Its prescribed character value gives the common
scalar. This argument derives the result from periodicity and imposes no
finiteness assumption on the family.
