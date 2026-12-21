# Test places and ordinary unit factors

`Langlands.Stabilization.Conventions.TestPlacesStatement` compares two
conditions at the omitted places. The first controls spherical Hecke tests.
The second arises when extending a function by unit factors. Work with
actual adelic points of an affine group scheme of finite type over a number
field $F$, in the ordinary case with no central quotient. Fix subgroups $K_i$
of the local groups. For the trace formula take the prescribed compact
subgroups, hyperspecial at the unramified places in the comparison.

## What gets omitted

Arthur, *The endoscopic classification of representations*, p. 129 describes
the finite level of a Hecke type by bi-invariance under a compact open
subgroup. On p. 134 the set $S$ for the test contains the infinite places
and $f$ is unramified outside $S$. In the spherical interpretation used here,
`sphericalAt K f v` means that insertion of $K_v$ by `ofPlace` lands in
`biStabilizer f`. `arthurTestSets` consists of the finite sets containing
infinity off which this holds. This concerns the test only. The separate
condition on $G$ on p. 139 is expressed by also containing
`exceptional (fun v => groupUnramified (atFinite G v))`.

Mœglin–Waldspurger VI.1.1 completes a tensor at the places outside $V$ by
$1_{\widetilde K_v}$. In the ordinary chart with $\widetilde K_v=K_v$,
`unitAt K f v` asks for the resulting one-variable identity
$$f(x)=1_{K_v}(x_v)f(y),\qquad y_v=1,\quad y_i=x_i\ (i\ne v).$$
`mwUnitSets K f R` imposes this identity outside a finite set containing
infinity and $R$ (take `mwRam D` for the base ramification convention).
It specifies the off-set factor condition only. No tensor decomposition at
the remaining places or normalization of measures is asserted.

The identity at $v$ is equivalent to `sphericalAt` together with
`supportedAtLevel`, which says $f(x)\ne0\Rightarrow x_v\in K_v$.
Thus a set is in `mwUnitSets` exactly when it is in `arthurTestSets`, contains
$R$, and satisfies the support test at each omitted finite place.

## Finiteness

The theorem gives the least Arthur test set under uniform integrality of
$K$ and bi-invariance at an open finite adelic level. Uniform integrality
means each regular function is integral on the entire $K_v$ for almost all
finite $v$. The open level suffices for this conclusion even without
compactness of the level or a condition on the archimedean types.

For `IsAdelicTestFunction`, assume uniform integrality, openness of each
finite $K_v$, and that every adelic point belongs locally to $K_v$ at almost
all finite places. For finite $R$ the theorem gives the least MW unit set.
In each case the least set is infinity and the failures of the indicated
local test, together with $R$ in the second case. Compact support here is
on the group itself. This finiteness argument does not apply as stated to
functions compactly supported only modulo a noncompact center.

## Sources

* `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  §§3.1–3.3, printed pp. 129, 134 and 139.
* `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`,
  VI.1.1 pp. 592–593, definition of $1_{\widetilde K_v}$ and extension of tests.
