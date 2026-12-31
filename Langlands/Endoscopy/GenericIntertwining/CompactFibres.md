# Continuing compact restrictions along a weight

For a continuous complex linear weight $p$ on the parameter space, `LocalFibres` asks that a same-Levi operator on a flat section have identical restrictions to $K$ at two parameters of equal weight near a single initial point. This is an internal analytic criterion for the reduction to one weight in a maximal step of AGIKMS §§2.1–2.3.

Let $\gamma$ be an entire section of $p$. Suppose the operator has an `AlongCurve` expansion with denominator $d$ avoiding zero at $\gamma(z)$ for sufficiently small nonzero $z$. `LocalFibres.project` proves the compact identity between $s$ and $\gamma(p(s))$ simultaneously for all flat inputs on the open dense set where $d$ is nonzero at both points.

For any linear test of the output on $K$, write its value as $a(s)$ and its cleared expansion as $n(s)$. The coefficients are entire and the output sections in the expansion are flat, so $n$ is entire and $d a=n$ wherever $d$ is nonzero. For a new complex variable $w$ set

$$u=s+w(\gamma(p(s))-s).$$

Then $p(u)=p(s)$. Near the initial point with $w=0$, the local hypothesis gives

$$d(s)d(u)\,d(u)n(s)=d(s)d(u)\,d(s)n(u).$$

The common prefactor gives equality even on the zero sets. Both sides are entire on the product space, so the identity holds everywhere. At $w=1$ cancel the nonzero factors and use separation by linear tests. Nonvanishing of both denominators somewhere follows by taking $s=\gamma(z)$ on the punctured germ. Their simultaneous nonvanishing hence gives the required open dense domain independently of the input and test. The argument needs no initial convergence on the section itself.
