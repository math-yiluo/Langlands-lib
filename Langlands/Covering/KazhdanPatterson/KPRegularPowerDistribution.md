# Evaluation of a distribution over regular power fibers

Let $y$ be regular semisimple in $\mathrm{GL}_r(F)$ for a characteristic-zero
nonarchimedean local field, $n$ a positive integer and $\mu$ a bi-invariant
Haar measure. Suppose a distribution $\Theta$ has local value $b(t)$ relative
to $\mu$ at every root $t^n=y$. Let $a$ be a complex function locally constant
at each of those roots. Write $\Delta$ for `kpWeylDiscriminantFactor`.

`KPRegularPowerDistributionStatement` says that for every compact open $B$
inside a sufficiently small neighborhood of $y$, any Schwartz–Bruhat function
of the form
$$
f(z)=1_B(z^n)\frac{\Delta(z^n)a(z)}{\Delta(z)}
$$
satisfies
$$
\Delta(y)|n|_F^r\Theta(f)=\mu(B)\sum_{t^n=y}\Delta(t)b(t)a(t).
$$
The sum uses `finsum` with the root equation as a condition, as in the
character lift identity. The coefficient is left general to accommodate
weighted sums of translates on the cover.

`kpRegularPowerDistribution` derives the identity from `kpRegularPowerWeights`.
Choose root neighborhoods where the distribution acts by the specified local
value and both Weyl factors and the coefficient are constant. On the disjoint
compact open pieces above $B$, expand the test as a finite linear combination
of characteristic functions. Applying the distribution gives a sum of the
piece volumes times the corresponding local values and test values. The
weighted volume identity simplifies each summand, and finiteness of the fiber
identifies the resulting sum with the conditional sum.
