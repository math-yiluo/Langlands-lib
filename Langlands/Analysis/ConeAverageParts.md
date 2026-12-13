# Averages and the integral of the absolute value

For additive Haar measure on a finite-dimensional real normed space, compact $K$, smooth $\varphi$ supported in $K$ and a word $w$, `avg_word_bound` gives a constant $C\ge0$ independent of $t$ and $f$ with
$$
(t^2)^{|w|+\dim V}\left|\int_K \varphi(y)D_w f(t^2y)\,d\mu(y)\right|
\le C\int_{t^2K}|f(z)|\,d\mu(z).
$$
Here $t>0$ and $f$ is smooth on any open set containing $t^2K$. This is the step converting integral information about compact Cartan tests into bounds for their averaged derivatives.

For the empty word, bound the density by a nonnegative constant on $K$ and use the scaling formula for Haar measure. For the induction step, `by_parts` transfers the outer derivative to the density. The derivative of $y\mapsto f(t^2y)$ in direction $v$ contributes $t^2 D_v f(t^2y)$. The density and its derivative vanish outside $K$, so the three products required by the integration by parts formula are integrable by continuity on $K$. This also identifies the whole-space integrals with the integrals over $K$. The new density $D_v\varphi$ is smooth and still supported in $K$. Taking norms removes the minus sign, and induction gives the asserted power.
