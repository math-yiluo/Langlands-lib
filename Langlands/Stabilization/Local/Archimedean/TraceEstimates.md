# Uniform estimates for the symmetric local trace formula

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* II, IX.8.4, printed pp. 1119–1124, give a bound in (ii) of the proposition and use (5)–(6) in its proof. `TraceEstimatesStatement` treats the operations on these bounds, with a real normed spectral parameter space $X$ in affine coordinates.

## The estimate

A `TraceControl` on a type of tests $T$ specifies a strictly positive, bounded above scale $\delta$ and a cone `semi` of nonnegative functions containing zero and closed under addition and nonnegative multiples. The motivating scale is $\inf_{\gamma\in\operatorname{supp}(a)}D^{\tilde G}(\gamma)$ on nonzero tests with compact support in the regular locus modulo conjugation, in the fixed relatively compact chart. At the zero test one can set the scale to one for families vanishing there. The intended cone consists of finite sums of suprema of absolute values of constant coefficient derivatives. Positive coefficients can be absorbed into the operators. The axioms concern these numerical bounds alone.

`P.Rapid u` asks for $C^\infty$ dependence of $u(a,\xi)$ on $\xi$ and, for each $N,n\in\mathbb N$, a single $d\in\mathbb N$ and $p$ in the cone such that
\[
 \delta(a)^d(1+\|\xi\|)^N\|D^nu(a,\xi)\|\le p(a)
\]
for every $a,\xi$. The derivative is the iterated real Fréchet derivative, with its operator norm. In the finite dimensional application this bounds each constant coefficient derivative of order $n$ by evaluation on fixed vectors and finite linear combination. Conversely one can bound that norm by a constant times a finite sum of coordinate derivative bounds, using a common exponent via boundedness of $\delta$.

## Operations

* These families form a complex submodule.
* `P.Controls Q r` requires $\delta_P(a)\le c\delta_Q(r(a))$ for a fixed $c>0$ and, for each $p$ in the cone of $Q$, a $k$ and a $q$ in that of $P$ with $\delta_P(a)^k p(r(a))\le q(a)$. Then pullback along $r$ takes $Q$-rapid families to $P$-rapid families. This includes the pattern of (5) with the second scale one and the comparison for proper Levi spaces after (6).
* Precomposition in the parameter with $\xi\mapsto e\xi+b$ for a real linear isometric equivalence $e$ preserves rapid estimates.
* For a Borel measure integrating some $(1+\|\xi\|)^{-N}$, each function at fixed $a$ is continuous, bounded and integrable.

The geometric construction of the test lift, verification of (5) and Arthur's estimates on weighted characters are separate inputs to the application of this calculus.
