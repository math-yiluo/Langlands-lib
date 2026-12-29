# Comparing a section with a map from the intermediary

`LiftRatioStatement` gives a unique continuous torus coordinate $r:U\to B$ satisfying $\varphi(x)=k(r(x))g(p(x))$. Here $p:U\to W$ is continuous, $g$ is a section of the ambient group over $W$, and $\varphi$ lies over $p$. The coordinate satisfies $r(xy)=r(x)\,{}^{p(x)}r(y)$. If $p(x)=1$ and $\varphi(x)=i(t)$ then $r(x)=\iota(t)$. Replacing the section and map at $x$ by $k(a)g(p(x))$ and $k(b)\varphi(x)$ changes $r(x)$ to $(b/a)r(x)$.

The hypotheses `RatioTorus.Comparison` require continuous homomorphisms $g,\varphi$ inducing the same conjugation on the smaller torus $i$, the specified conjugation by $g$ on the larger torus, and a topological embedding $k$. The centralizer and factorization $i=k\iota$ are specified by `RatioTorus`.

In the auxiliary case of the third factor, the same argument applies separately in the two ambient groups over $W$. For $x=u(w)$ the coordinates in the auxiliary and original groups are $t_1(w)^{-1}$ and $t(w)^{-1}$ in the notation of KS. The auxiliary coordinate must be inverted when forming the ordered pair defining $a_T$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 44–45, the two maps on the intermediary and the two coordinate equations for a lift of a Weil element.
