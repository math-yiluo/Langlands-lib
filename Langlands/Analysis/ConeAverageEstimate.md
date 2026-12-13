# Uniform bounds from finite residual orders

This module combines the cone average estimates for use with radial identities on regular Cartan points. Let $F_a$ be smooth on an open set $\Omega_a$ containing $t^2K$ for $0\le t\le 1$, where $K$ is compact with nonempty interior. The two inputs to `estimate` are

* a bound $(ct^2)^q\int_{t^2 K}|F_a|\le B(a)$ for $0<t\le1$ with $c>0$ and fixed $q$,
* for each word $w$, an identity on $\Omega_a$ expressing $D_w F_a$ as a finite sum of $D_{u_j}F_{g_j(a)}$ with $|u_j|\le b$ for one fixed $b$, and each $B\circ g_j$ controlled by the prescribed nonnegative family $p$.

For a smooth density supported in $K$, use the identity in the average and interchange the finite sum and the integral by continuity on $K$. The bound `avg_word_bound` costs a power $(t^2)^{|u_j|+\dim V}$ for each summand. As $t\le1$, the integral estimate then gives a common exponent $2(b+\dim V+q)$ in $t$, with constants including $c^{-q}$. The lemma `weighted_bound` carries out this comparison. The finite sum is controlled, even when the words or the number of summands vary with $w$.

A smooth nonnegative bump supported in $K$ and equal to one at an interior point has positive Haar integral. Normalizing it and taking complex values supplies the density of integral one in `controlled_vertex`. This proves control of $|D_wF_a(0)|$ for each word. Finally `controlled_cover` combines estimates on a finite cover of the parameter set by adding the nonnegative majorants obtained on the individual pieces.
