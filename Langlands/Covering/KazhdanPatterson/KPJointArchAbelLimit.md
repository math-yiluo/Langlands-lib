# The weighted Abel integral at an archimedean scalar boundary

Let $w$ be an infinite place, $P$ the adelic projection at $w$, and
$\ell(x)=\log(\|x\|^{m_w})$ with the local multiplicity $m_w$. For a
continuous family $g(k)$ of local matrices on a compact parameter space
with finite measure $\kappa$, `archAbelIntegral` integrates the test
$f(y,k)$ against the weight

$$
  U(d,Py,g(k))=\texttt{abelRegularWeight}(d,Py,g(k))
$$

with respect to $\rho\times\kappa$, where $\rho$ is additive Haar measure
on the adeles. The local relative difference $d$ is a unit.

In `tendsto_archAbelIntegral` the values of the $d_i$ tend to zero, and
$f_i$ tends pointwise to a continuous compactly supported test $f_0$.
Eventually the tests are continuous and dominated in norm by a common
continuous compactly supported function. The limit test satisfies
`JordanArchCancellation` at $w$. Along any countably generated filter
with these properties the integrals tend to

$$
  -\int \ell(Py) f_0(y,k)\,d(\rho\times\kappa)(y,k),
$$

the negative of `jordanLogMass`.

The key estimate `exists_abelRegularWeight_bound` follows from the two
matrix descriptions in `KPJointAbelBoundary`. For $\|d\|\le 1$, $x\ne0$
and matrices $g$ in a fixed compact set,

$$ |U(d,x,g)|\le C+|\ell(x)|. $$

When $\|x\|\le\|d\|$ the upper shear has parameter $x/d$ in the closed
unit ball. The remaining logarithm satisfies
$|\ell(d)|\le |\ell(x)|$. When $\|d\|\le\|x\|$ the lower shear has
parameter $d/x$ in the same ball, and the logarithm is already $\ell(x)$.
Continuity of both shear maps and the simple-root height bounds their
contributions by compactness.

The set $Py=0$ is null by `ae_infiniteProjection_ne_zero`. The estimate
applied to the common dominating test gives an integrable bound by
`integrable_jordanLogMass`. Thus dominated convergence and
`tendsto_abelRegularWeight` give the integral with weight
$2Z(g(k))-\ell(Py)$, where $Z$ is `abelPlaceHeight`. Fubini and
`integral_eq_zero_of_jordanArchCancellation` remove the first term at
fixed $k$. This explains the sign of the remaining logarithm.
