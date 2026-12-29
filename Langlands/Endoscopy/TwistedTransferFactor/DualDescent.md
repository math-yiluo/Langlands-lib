# Descent of the dual comparison cocycle

`DualDescentStatement` constructs the unique continuous cocycle $a$ on $W$ satisfying $a(p(x))=[r(x)^{-1},s(x)]$ for every lift $x$ along a quotient homomorphism $p:U\to W$. The coordinates $r:U\to B$ and $s:U\to C$ are continuous cocycles for the actions through $p$. On each kernel element their values must come from one common torus element under $i:T\to B$ and $j:T\to C$. The target is the quotient of $B\times C$ by all pairs $(i(t)^{-1},j(t))$.

`DualPullback` requires the simultaneous image of the two maps to be stable under the Weil action. Its `quotient` uses the induced action of `StableQuotient` and the quotient topology. In the z-pair comparison, $B$ is the auxiliary dual torus, $C$ the original dual torus and $T$ the smaller dual torus. The formula for $a$ uses the order $(t_1(w),t(w)^{-1})$ of KS, with $r(x)=t_1(w)^{-1}$ and $s(x)=t(w)^{-1}$.

The change formula concerns any other descended coordinates. At a lift $x$ assume $r'(x)=(\nu/i(h))r(x)$ and $s'(x)=s(x)/j(g)$. Then

$$a'(p(x))=[\nu^{-1},j(h/g)]\,a(p(x)).$$

Thus the change of the auxiliary map enters inversely, while the two changes of sections contribute through their quotient. This calculation precedes passage to the relative hypercohomology class.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 44–45, the map on the intermediary, the quotient by the dual torus, and the formula for the cocycle from a lift. The variation formula follows by dividing these representatives.
