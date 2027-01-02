# Pullback in the measures of a single chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.5.8–9, pp. 828–832, applies VII.4.6, pp. 809–811, to two different groups. One application pulls back from an elliptic occurrence with modified Tamagawa number $t=\tau(\bar H)$. The other pulls back from a connected centralizer with $t=\tau(H)/v$ for the common split covolume $v$. `DescentPullbackStatement` isolates the two uses of the same identity parameter calculation for the distinguished term of VII.9.7, pp. 931–932. It takes a single upper group and chart, independently of the other test in the comparison of VI.5.6, pp. 698–699.

`Model` realizes a marked pair with numbers $t$ and $1$ in a [stable covering family](CoveringStable.md) with realized levels. The point of the lower marking is the prescribed identity. The upper marking has the [identity fibre condition](CoveringSpecialization.md) and the rational and endoscopic [localization data](ParameterLocalization.md) of VII.1. The comparison and its constituent statements are hypotheses. In particular the model supplies the specified modified numbers.

Write $A$ for the lower identity parameter coefficient evaluated using the lift of stable tests, $B$ for the upper ordinary unipotent coefficient and $c$ for the product of the Haar masses of the compact reference sets. The upper marked coefficient equals $B$, and $c$ is nonzero. Write $q$ for the ordinary pullback in reference measures, $s$ for the lower lift and $\operatorname{cl}$ for stable projection in the relevant group.

* Suppose a stable functional $D$ on the upper group gives the chart value on raw tests and $\operatorname{cl}(qf)=c\,p(\operatorname{cl} f)$ for a stable pullback $p$. Then $D\circ p=t^{-1}A$.
* Suppose the upper chart satisfies the extension and support conditions and $B$ is stable. For a single stable test $y$ downstairs and raw test $k$ upstairs, suppose $\operatorname{cl}(q(sy))$ is represented by a raw test $\phi$ such that $\phi-ck$ has zero exponential germ. Then $t^{-1}A(y)$ equals the chart value of $k$.

The two conclusions have separate hypotheses. Neither of them asserts existence of the marked family or the matches of tests.
