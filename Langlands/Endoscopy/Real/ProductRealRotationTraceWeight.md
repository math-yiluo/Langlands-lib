# Detecting densities by one weighted square norm

Let $R$ be of inner type, $Y=R.\mathrm{zeroGroup}$, and $\mu$ a measure on $Y$.
For $f$ in `TestFunction R 1`, write $f_0$ for its restriction to $Y$.
Given a complex function $w$ such that $f_0w\in L^2(\mu)$ for every such $f$,
`weightedSlice` is the complex linear map $f\mapsto [f_0w]$.

`hasSliceDensity_iff_weightedSlice` characterizes the condition `HasSliceDensity`
from `ProductRealRotationTraceLocalTests` for a complex linear functional $T$.
There is a density $b$ with $T(f)=\int f_0 b\,d\mu$ and $f_0 b$ integrable for
every $f$ if and only if there exist a single weight as above and a real constant
$C$ with
$$
   |T(f)|\le C\,\|f_0w\|_2 \qquad\text{for all }f.
$$
Neither a Haar assumption nor compactness of $Y$ is required.

## Derivation

A bound makes $T$ vanish on the kernel of the weighted restriction. The induced
functional on its range is bounded. Extend it by Hahn–Banach and apply the Riesz
representation theorem to obtain $T(f)=\langle r,[f_0 w]\rangle$. The $L^2$
inner product formula gives absolute convergence and density $w\overline r$.

Conversely `locallyIntegrable_iff_tests` gives local integrability of $b$. Choose
a compact exhaustion $K_n$ of $Y$ and set
$$
 B_n=1_{K_n}|b|,\qquad c_n=2^{-n}/(1+\|B_n\|_1),\qquad d=\sum_n c_n B_n.
$$
The summands have summable integral norms. The series lemmas of
`Langlands.Analysis.TraceClassKernelDiagonalCore` give integrability and almost
everywhere convergence. On each $K_n$ one has $d\ge c_n|b|$ almost everywhere.
Thus $r=\sqrt d$ is square integrable and $w=b/\sqrt d$ (zero where $d=0$)
satisfies $b=w\overline r$ almost everywhere. If $t$ is continuous with support
in $K_n$, then $|tw|^2\le |t|^2|b|/c_n$ almost everywhere. This gives the
required weight for every test. Cauchy–Schwarz supplies $C=\|r\|_2$.

This criterion applies to the density condition separately from any prescribed
values on an open subset. It supplies no estimate for a particular trace.
