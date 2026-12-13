# A uniform lower bound near a Cartan shift

Fix a θ-stable Cartan, a finite family of roots $\alpha_i$, a complex-valued real-linear form $\rho$ on its Lie algebra and a family $g_n$ in the Cartan subgroup with $a_i(n)=\xi_{\alpha_i}(g_n)\ne 1$. Write
$$
 P_n(y)=\prod_i(1-a_i(n)e^{\alpha_i(y)}).
$$
Assume nonzero $f_n$ in a fixed finite-dimensional complex space of real analytic functions satisfy $f_n(y)=e^{\rho(y)}P_n(y)\theta_n(y)$ whenever all the factors of $P_n$ stay nonzero along the segment from zero to $y$.

For any ultrafilter on the index type, `exists_cartan_shift_bound` finds a shift $x$, a neighborhood $V$ of $x$, a scalar $|c|\le1$, and $\delta,\varepsilon>0$. Eventually the shifted values $a'_i=a_i(n)e^{\alpha_i(x)}$ satisfy $\delta(1+|a'_i|)\le |1-a'_i|$ for every $i$. Also eventually, for every $y\in V$, all the factors of $P_n(y)$ are nonzero and
$$
 \varepsilon|f_n(0)|\le |P_n(x)|\operatorname{Re}(c\theta_n(y)).
$$

`normalizedSliceDenominator` takes compressed values $b_i$ and forms
$$
 D(x,b,y)= e^{\rho(y)}\frac{\prod_i H(b_i,\alpha_i(y))}{|\prod_i H(b_i,\alpha_i(x))|},
$$
where $H$ is `shiftedRootFactor`. For $b_i(n)=a_i(n)/(1+|a_i(n)|)$ the common positive normalization cancels, leaving $e^{\rho(y)}P_n(y)/|P_n(x)|$. By `exists_open_cartan_shifts` there is a nonempty open set on which all limiting factors are nonzero and the segment condition holds eventually for every point. Thus at each center in that open set the normalized denominator has a nonzero joint limit by finite products and continuity. Apply `exists_analytic_quotient_lower_bound`, take a product neighborhood inside the resulting eventual set, and substitute the formula for $f_n$. Finally choose $\delta$ so that $\delta(1+|e^{\alpha_i(x)}|)$ is strictly smaller than the modulus of every limiting factor at the selected center. The inequality persists eventually, giving the relative separation after multiplying by $1+|a_i(n)|$.
