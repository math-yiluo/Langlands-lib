# Parameter classes and the two maps of global descent

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed pp. 838–839 (the group $P$, change of representative,
$p_1$, $p'_2$, $p_2$) and p. 841 (2) for the connecting map convention.

In `DescentChart` let $T$ be the full torus, $q:T\to A$ the quotient by the
connected fixed torus and $p:T\to B$ the quotient by the centre. The
differential $d:A\to B$ sends $q(x)$ to $p(x\theta(x)^{-1})$.
`liftedCycles` consists of pointwise lifts $(t,s)$ for which
$(q\circ t,p(s))$ is a continuous total cycle of `TorusComplex`. Thus the
topological group assumption is on $A$. `liftedBoundaries` is the preimage
of the total boundaries. Their quotient `Parameters` presents
$P=H^{1,0}(W;A\to B)$, since surjectivity of the coordinate maps lets one
lift each entry. `DescentEdgesStatement` spells out equality in this quotient.

* The first homomorphism is induced by $\pi(p(s))$ for any $\pi:B\to S$
killing the differential. Applying the Weil action before $\pi$ gives the
same value. For MW's equivariant projection to $\widehat S_{\bar H}$ this
is the invariance required of $p_1$.
* The second is represented by
$k(w)=t(w)\theta(t(w))^{-1}s\,\sigma_w(s)^{-1}$. Its matrix image under $j$
is `obstruction`. It is a continuous central cocycle, with no assumption that
$t$ is a cocycle or is continuous in $T$. Continuity of the induced map
$A\to\widehat G$, $q(x)\mapsto j(x\theta(x)^{-1})$, is required.

The ambient target for the second map is the group of all $T$-valued
cochains modulo `localKernel`. This subgroup tests each local Weil map $f_i$
by a possibly different central coboundary $z_i\sigma_{f_i(w)}(z_i)^{-1}$.
Only the classes of continuous central cocycles are used for $p_2$. The last
biconditional compares a value with any central cochain by the Library's
`Cohomologous` in every pulled-back L-group. With all localizations and a
central cocycle this implements equality modulo the kernel of localization,
without identifying the entire ambient quotient with a cohomology group.
This comparison assumes the centre lies in the image of $j$.
