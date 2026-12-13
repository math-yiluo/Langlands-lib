# Averages and derivatives of right translates

For an s-finite right-invariant measure on a measurable group and $1\le p<\infty$, `lpNorm_le_of_rightAverage` bounds $\|h\|_p$ by $C\|f\|_p$ when both functions are in $L^p$, $f$ is measurable and
$$\lvert h(x)\rvert\le C\int\lvert f(xa(s))\rvert\,d\nu(s)$$
for a probability measure $\nu$, a measurable map $a$ and $C\ge 0$. Right invariance makes the integral in $x$ of $|f(xa(s))|^p$ constant in $s$, giving integrability on the product. Jensen's inequality for the power $p$ followed by Fubini gives the estimate. Where the average of absolute values is undefined, Lean assigns it zero, so the assumed pointwise bound already forces $h(x)=0$ there.

`HasRightDerivative a f h` means that for every $x$ the function $s\mapsto f(xa(s))$ has derivative $h(xa(s))$ everywhere. For `lpNorm_add_smul_le_of_rightDeriv`, let $a$ be a measurable curve with $a(0)=1$. Assume that $u(s)=f(xa(s))$ has successive derivatives $v(s)=h(xa(s))$ and $w(s)=z(xa(s))$, with the second continuous for each $x$. Assume also that $f,h,z$ belong to $L^p$ and $z$ is measurable. Differentiating $u(st)+(1-s)t v(st)$ in $s$ gives $(1-s)t^2 w(st)$. The fundamental theorem of calculus on $[0,1]$ bounds $|u(t)-u(0)-t v(0)|$ by $t^2\int_0^1 |w(st)|\,ds$. Apply the average estimate, right invariance and the triangle inequality to obtain
$$\|f+t h\|_p\le\|f\|_p+t^2\|z\|_p.$$

These estimates are derived for coefficient functions. `LpLimitNorm.eq_of_rightTranslate` transfers right-translation invariance to the limiting norm, and `LpLimitNorm.add_smul_le_of_rightDeriv` divides the last inequality by the normalizing norm and passes to the common ultrafilter limit.
