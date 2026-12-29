# Weyl shifts on parameter lifts

This is the group calculation of Arthur, *A stable trace formula II. Global descent formulas*, §3, pp. 40–43, in the common dual torus. It separates the calculation with fixed cosets from the geometric identification of those cosets.

In `WeylData` the additive Galois modules $B\hookrightarrow T$ with injection $j$ model the descendant dual centre in the dual torus. The group $W$ models Arthur's $W_d$ and acts compatibly with Galois, fixing $j(B)$ pointwise. The torus point $s$ is Galois-stable modulo $j(B)$. The subgroups $N\le J\le W$ (`connected` and `intersection`) model $W'_d$ and $W'\cap W_d$. We require $N$ Galois-stable and $J$ to fix $s$. These data are abstract, without a root datum realization hypothesis.

`rational` is the subgroup of elements normalizing $N$ such that $w^{-1}\gamma(w)\in N$ for every $\gamma$. Thus the coset $wN$ is fixed while $w$ can vary. Intersect with `preserves`, the subgroup of elements preserving $s$ modulo $j(B)$, to get the group $L$ of `representatives`. It contains $N$. For $w\in L$, write $ws=s+j(b_w)$. Pointwise fixedness on $j(B)$ and injectivity give $b_{uv}=b_u+b_v$. Since $\gamma(w)s=ws$ and $\gamma(s)-s\in j(B)$, applying $\gamma$ to the displayed equality gives $\gamma(b_w)=b_w$.

For smooth modules and a coefficient map $f:A\to B$ over a number field, `shift` projects $b_w$ to the twist group via `fixedMap`. Its kernel $M$ is exactly the subgroup preserving $s$ modulo $jf(A)$. `transport_iff` shows that $s+j(x)$ and $s+j(y)$ are related modulo $jf(A)$ by an element of `rational` precisely when the difference of $y$ and $x$ modulo $f(A)$ is a shift. In particular this condition is independent of the lifts to $B$.

For finite $W$, `order` counts the successive coset spaces in $N\le J\cap L\le M\le L$ to give

$$
|L/N|=|\operatorname{im}(\text{shift})|\,|M/(J\cap L)|\,|(J\cap L)/N|.
$$

These three coset spaces are `descendantOuter`, `pairOuter`, and `components`. The geometric comparisons with automorphisms and the rational points of the component quotient are separate from this result. In particular the calculation does not replace rational points of the quotient by the quotient of rational points.
