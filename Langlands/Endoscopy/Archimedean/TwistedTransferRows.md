# Continuing the finite trace expansion in the twist variable

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.3, pp. 460–461, extend elliptic transfer by twists and induction. The support argument of IV.3.4, p. 463, evaluates the Paley–Wiener coordinates against a fixed finite expansion of the transferred elliptic distribution. `TwistedTransferRowsStatement` isolates an analytic step for using such a formula when first given on the imaginary twists.

Take a family of infinitesimal blocks $B_a$ with chosen type maps $j_a$, a shift $\delta$, and a complex linear map $\Phi$ from a vector space $E$ into the product of the associated Levi Paley–Wiener spaces. For an ambient spectral type $q$ and twist dimension $m$, `twistSpan` is the complex span of functions
$$
(z,f)\longmapsto \operatorname{traceAt}(\Phi,a,x,p(z))(f),
\qquad z\in\mathbb C^m,\quad f\in E.
$$
Here $x$ is `Transferred` at type $q$ in $B_a$, and $p$ is any entire map into the twist parameter space at $a$. The trace is evaluation of the linear extension of the coordinates of $\Phi(f)$ to $x$. Each summand uses one fixed $a,x,p$ for all $z,f$. The span allows sums over several components and includes zero for an irrelevant Levi.

Each such finite combination is entire in $z$ for every $f$. At any fixed $z$ the resulting function of $f$ belongs to `transferSpan` at $q$. Now take a second linear map $T$ on $E$ into a product of Paley–Wiener spaces $Q_b$ with ambient labels $q(b,i)$ for their coordinates. `ImaginaryRows` assumes that each coordinate of $T$ agrees on purely imaginary twists for all $f$ with one element of `twistSpan` at its own label and dimension. The statement concludes that each full coordinate belongs to the same span, and hence that each point evaluation belongs to `transferSpan` at its indicated type. The required identity on imaginary twists remains an input. No global bound on the number of summands across different rows is assumed or asserted.
