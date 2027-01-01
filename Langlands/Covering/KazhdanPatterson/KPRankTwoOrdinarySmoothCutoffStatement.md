# A smooth ordinary test at the canonical height cutoffs

`KPRankTwoOrdinarySmoothCutoffStatement` asserts `OrdinarySmoothCutoff` over each number field. Choose one maximal compact subgroup with the Iwasawa and torus data used to define the rank-two canonical height cutoffs. These cutoffs are measurable and compact and the measures of their complements tend to zero.

Let $V$ be a finite set of finite places. Let $B$ be a scalar multiple of the integrated action of a smooth adelic test fixed on the left by the spherical subgroup at every finite place outside $V$. No compact-finiteness condition at infinity is imposed. There is a function $J(R,l)$ of the cutoff parameter and the outside Hecke word. For every outside place $w$ the expression

$$J(R,(w,4,-2)::l)-8J(R,(w,2,-1)::l)+16J(R,l)$$

has a `LineAsymptotic`. After subtraction of a linear term in $R$ with slope depending on $l$, the limit as a function of $l$ is a `LineTrace`. The combination corresponds to the square of the normalized discriminant $\mathrm{tr}^2/\det-4$ by the word convention of `KPRankTwoSatakeMoments`.

Write $T$ for the word operator applied on the left of $B$. Whenever the discrete compression of $T$ is trace class and $T$ equals $b$ times the integrated action of a continuous compactly supported test $g$, its ordinary discrete cutoff trace plus $J(R,l)$ equals $b$ times the integral of `canonicalPeriod` of $g$ over the cutoff. The same $J$ works for all these presentations. The statement makes no assertion of trace class or existence of $g$ for individual words.

This is an internal extension of `ordinaryCutoff_period` to smooth single tests. Its ingredients are a finite convolution factorization retaining the outside left symmetries, the continuous correction for smooth pairs from `KPRankTwoBorelSmoothStatement`, and the trace of projected rows on compact cutoffs from `HasCutoffRows.trace`. Taking these traces before summation allows the global trace-class hypothesis to be imposed on the total discrete compression alone.
