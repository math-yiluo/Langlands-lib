# The correction for one simple reflection

The negative simple root parameter is the reciprocal root value. After removing its
contribution to the principal lowering element, all remaining components can be
lifted in the common subgroup. Uniqueness of normalized transporters and the
rank-one Gauss factorization then give `simple_step`.

This is the one-reflection case of the transition in
`KostantCorrectionStatement`. Put $H=z.\mathrm{vector}$, $t=a(H)$,
$A=x_a$, $B=x_{-a}$ and $m=a^\vee(t)n_a$. Let $E_{-b}$ be the tangent of
the negative simple map at the unit tangent of the additive group.
The dual-number point representing the toral tangent has character value
$1-\varepsilon t$ for $-a$. The equality
$$
\varepsilon+(1-\varepsilon t)t^{-1}=t^{-1}
$$
and equivariance of $B$ prove
$\operatorname{Ad}(B(t^{-1}))H=E_{-a}+H$. In this calculation naturality
of the additive coordinates identifies the constant group point over the
dual numbers, and the tangent $E_{-a}$ is evaluated at $\varepsilon$.

By `KostantRootMaps.sum_neg` the principal lowering element $f$ is the sum
of the $E_{-b}$. Apply $\operatorname{Ad}(B(-t^{-1}))$ to the sum over
$b\ne a$ and call the result $e$. Each tangent has weight $-b$ by
`LinkedRoots.tangent_mem`. By `KostantRootAction.shifted`, conjugation adds
only terms with weights $-b-ja$ for $j\ge1$. These and $-b$ have positive
depth and positive wall degree because the wall degree of $-a$ is zero.
Thus $e\in F_0$ in the filtration of `KostantCorrectionElimination`. Choose
$v\in U^-\cap mU^-m^{-1}$ carrying $H$ to $H+e$. It follows that
$B(t^{-1})v$ carries $H$ to $H+f$.

By `kostantBigCell` there is $u\in U^+$ taking $H+f$ to $Y$, and the
normalized transporter $C$ must be $uB(t^{-1})v$ by uniqueness.
The identity `simple_factor` gives
$$
Cm=(uA(t))\bigl(B(-t^{-1})(m^{-1}vm)\bigr).
$$
The two factors belong respectively to $U^+$ and $U^-$. By `simple_translate`,
$m$ carries the reflected toral vector back to $H$, so $Cm$ is the desired
normalized transporter from that vector to $Y$.
