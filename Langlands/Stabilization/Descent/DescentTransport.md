# Transport of the two adelic representatives

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.6.10 (5), printed pp. 870–871, compare the pairings

$$
\langle (V_S,t),p(j)\rangle=\langle V_{\bar S},\bar s\rangle.
$$

`DescentTransportStatement` is the algebraic calculation with lifts that yields this equality. It uses `TwistedElliptic.CoeffComplex` in degrees $-1,0$ for the target and degree $-1$ for the source, with trivial unused groups. In the application the map on total classes is

$$
q_1:H^1(\mathbb A_{\bar F}/\bar F; S_{\bar H})\longrightarrow
H^{1,0}(\mathbb A_{\bar F}/\bar F; S_{\rm sc}\xrightarrow{1-\theta}(1-\theta)(S)).
$$

`TransferLifts` records the operations needed before dividing out rational points. `G` carries the simply connected computation, `H` allows multiplication with the twisted elements (one can work in an ambient group containing the twisted component), and $\rho$ projects the former to the latter. The commutative groups `B`, `T`, `C` carry the simply connected torus points, their target torus and the image of $1-\theta$. The maps $i,j,k$ realize them in the ambient groups. In multiplicative notation $k(\mathrm{diff}(b))=j(b)\eta j(b)^{-1}\eta^{-1}$. The projections $\pi,\nu$ must annihilate the indicated rational terms and be compatible with the indicated action and differential.

`Representatives` writes $r=r[d]_{\rm sc}$, $r_0=r[d]$, $g=i(t_1)ru$ and $\rho(r)=j(z[d])^{-1}r_0$. Write $a_\sigma=x\sigma_{G^*}(x)^{-1}u_{E^*}(\sigma)$ and $\bar a_\sigma$ for the analogous descended prefactor of p. 871 in the ambient group. The lifted cocycles have the formulas

$$
i(V_\sigma)=a_\sigma\sigma(g)g^{-1},\qquad
i(\bar V_\sigma)=r\big(\bar a_\sigma\sigma(u)u^{-1}\big)r^{-1}.
$$

The input on rationality is placed in the ambient group. It requires $(a_\sigma\sigma(r)r^{-1})(r\bar a_\sigma r^{-1})^{-1}$ to be rational. The action on `B` is transported by $a_\sigma$. For the other component, $u$ centralizes $\eta[d]$, $r_0$ conjugates it to $\eta$, and $k(c)=\rho(g)\eta[d]\rho(g)^{-1}\eta^{-1}$.

Given cycles represented by these formulas after projection, the conclusion gives both boundary equations, equality of classes under $q_1$, and equality of the evaluations under duality with $p_1$ and the parameter identity $p_1(p(j))=\bar s$. The coboundary convention is $(\sigma_S(t_1)t_1^{-1},(1-\theta)t_1)$. The theorem takes the lifted data, rationality, the quotient compatibilities, duality and the parameter identity as inputs. It does not construct the global tori, prove the factorization lemma of VII.6.8, or establish the arithmetic hypotheses of the comparison.
