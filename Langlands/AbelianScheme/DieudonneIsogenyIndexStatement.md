# Integral Dieudonné index of an isogeny

Let $f:A\to B$ be an isogeny over an algebraically closed field $k$ of
characteristic $p$. For a finite Dieudonné realization extended by inverse
limits to the $p$-divisible towers, write $\varphi$ for the integral pullback
from the module of $B$ to that of $A$.
`FiniteDieudonneRealization.IsogenyIndexStatement` asserts injectivity of
$\varphi$ and the formula

$$
\operatorname{length}_{W(k)}\operatorname{coker}(\varphi)=v_p(\deg f).
$$

The degree is the native finite flat rank at any point of $B$. The Lean
formula uses the natural number value of the length. The origin of this
comparison is the finite group scheme kernel order at a level large enough
to annihilate the cokernel and detect the full $p$-part of the degree.
