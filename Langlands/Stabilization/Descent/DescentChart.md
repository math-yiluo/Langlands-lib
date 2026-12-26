# Torus equivalence and the descent parameter

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed pp. 837–838 (definition of $p$ and change by $x$), pp. 839–841
(injectivity and the cocycle calculation). The global matrix conventions are
those of `GlobalEndoscopicDatum` and `GlobalEndoscopicDatum.IsEquivalence`.

`DescentChart` records the part of the torus diagram used here. The map $j$
embeds $T=\widehat S$ in the dual group. The two equivariant quotient maps
$q:T\to A$ and $p:T\to B$ have kernels given by the connected twist-fixed
torus and the dual centre in $T$, respectively. In these coordinates
$A=\widehat S/\widehat S^{\widehat\theta,0}$ and $B=\widehat S_{ad}$.
The `TorusComplex` has $d(q(x))=p(x\theta(x)^{-1})$ and uses continuous
Weil cochains. The matrix $r(w)$ represents the normalizer cocycle of p. 837
together with the ambient Weil action, inducing $\sigma_w=w_S$ on $T$.

A `Presentation` of a global datum $D$ uses $\widetilde s=j(s)\widehat\theta$
and the cochain $t$ of p. 838. Its lift condition says that
$(j(t(w))^{-1}r(w),w)$ belongs to the global subgroup. In the formula on
p. 838 this element is the product of the endoscopic normalizer correction
and $g_w$. Continuity is required only after applying $q$. The intersection
hypothesis says that $j(T)\cap\widehat G'$ is contained in the connected fixed
torus. In the source this follows because the latter is a maximal torus in
$\widehat G'$ and $j(T)$ centralizes it.

`DescentChartStatement` gives both cycle equations for $(q\circ t,p(s))$.
It identifies equivalence by $j(x)$ with multiplication of this pair by

$$\partial q(x)=\big(w\mapsto q(x)^{-1}q(\sigma_w x),\ p(x\theta(x)^{-1})\big).$$

Consequently two presented data are torus-equivalent exactly when the pairs
represent the same hypercohomology class, expressed by existence of a total
boundary. In particular the class is independent of the chosen presentation.
The result concerns data in one common torus diagram. Construction of the
diagram and the comparison of stable parameters and Weyl terms in (1)
on p. 840 are separate parts of the assertion about $J(H)$.
