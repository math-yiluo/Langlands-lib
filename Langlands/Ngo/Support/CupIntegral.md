# Integration on a product with a smooth proper first factor

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2,
pp. 117–118, the trace along the group action induces the cap product.
For a proper group, the action together with the group projection gives
product coordinates. The statement here computes integration in any such
product square using the bounded constructible smooth trace and proper
adjunction.

Work over a field of positive characteristic different from the prime
$\ell$. The schemes are quasi-compact, separated and locally of finite
type over the field. For $q:Z\to Y$ proper smooth of pure relative
dimension $d$, write $T_Z=\overline{\mathbf Q}_\ell(d)[2d]$ on $Z$.
Given $t_Z:T_Z\simeq\mathbf1_Z[2d]$, `IsCupIntegral` characterizes an
additive map $I$ from `cupRing` on $Z$ to `cupRing` on $Y$ by
`IsShiftedIntegral` for $q^*\dashv Rq_!$, the tensor unit comparison,
$t_Z$, and $\operatorname{Tr}_q:Rq_!T_Z\to\mathbf1_Y$.

Let $a:X\to\operatorname{Spec}K$ be proper smooth of pure dimension $d$,
let $b:Y\to\operatorname{Spec}K$ be the structure map, and suppose
$(p:Z\to X,q:Z\to Y)$ exhibits the fibre product. For
$r:p^*T_X\simeq T_Z$, `IsCupTraceComparison` means that

$$b^*Ra_!T_X\xrightarrow{\mathrm{Ex}_!}Rq_!p^*T_X
\xrightarrow{Rq_!r}Rq_!T_Z\xrightarrow{\operatorname{Tr}_q}\mathbf1_Y$$

is $b^*\operatorname{Tr}_a$ followed by the unit comparison.

`CupIntegralStatement` assumes that $K$ is separably closed and takes
$t:T_X\simeq\mathbf1_X[2d]$ as given. It asserts the existence of such an
$r$ and an integral $I$ using the identification transported from $t$ by
$r$ and pullback. For all total classes $x$ on $X$ and $y$ on $Y$,

$$I(p^*x\cdot q^*y)=\operatorname{cupScalar}_Y
  (\operatorname{cupTrace}_{X,t}(x))\cdot y.$$

The scalar trace projects to degree $2d$, restores the Tate twist via
$t$, and applies proper adjunction and the trace to the point.
