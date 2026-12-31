# Binary coordinates for an involution norm

`LinearStabilization.of_involution` converts the extra summands in the
even-degree case of `LocalDivisionTraceComparisonStatement` into a
single step of `LinearStabilization`. Here $L/K$ is a finite extension
in characteristic zero, $\tau$ a nonidentity involution over $K$, and
$c\in K^\times$ is outside the values of $y\tau(y)$.

Take the fixed field $E$ as the equalizer of $\tau$ and the identity,
closed under inversion. Choose $x$ moved by $\tau$ and put
$w=x-\tau(x)$. Then $w\ne 0$, $\tau(w)=-w$, and $d=w^2\in E^\times$.
The linear equivalence $(a,b)\mapsto a+bw$ from $E^2$ to $L$ has inverse

$$y\longmapsto \left(\frac{y+\tau(y)}2,\frac{y-\tau(y)}{2w}\right).$$

Both coordinates are fixed by $\tau$. In these coordinates $y\tau(y)$
equals $a^2-db^2$. This is the calculation in `involutionCoordinates`.

The first summand added to $f$ is $c\operatorname{Tr}_{L/K}(y\tau(y))$.
Use $l=c\operatorname{Tr}_{L/K}|_E$, a surjective linear functional
since its value at one is $c[L:K]\ne 0$. The second summand, added to $g$,
has no factor $c$, so its multiplier inside $l$ is $c^{-1}$. If the
binary form represented $c^{-1}$, inversion in $L$ would give an element
with norm $c$. The hypothesized isometry therefore supplies the terminal
isometry after one step, by reparametrizing the two copies of $L$.
