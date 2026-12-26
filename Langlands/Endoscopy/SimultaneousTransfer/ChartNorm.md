# Norm transport along isomorphisms of twisted charts

For the changes of auxiliary data and identifications of twisted spaces in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.5 p. 38 and I.2.6 p. 40, the matching relation must be compared in the two systems of coordinates. The results here are consequences of the pinned norm diagrams of I.1.8 pp. 11–12 and I.1.10 pp. 13–14. They apply to a source automorphism $L$ and an isomorphism $I$ between downstairs targets. The two target groups can differ.

`ChartIso.normInclusion` retains the linear isomorphism and the displacement of the twisted origin. Its geometric map is the point map of the base changed chart. `ChartIso.Aligns` asks that the two norm diagrams be aligned in the sense of `MW.LeviNorm.Aligned` under these translated maps. Thus it requires the isomorphisms of geometric torus points, conjugators, common origin shift and their compatibility with the two quotient maps.

## Transport of matches

`ChartIso.Aligns.geometric` proves that a pair corresponds exactly when its image does, without any regularity assumption. The forward implication is `MW.LeviNorm.Aligned.related`. In the reverse direction let $s$ be the source torus isomorphism, $u$ the shift, and $x,y$ the conjugators of the two pinnings. For the given parameter $v$ choose $t$ with $s(t)=vu^{-1}$. Write the given conjugators uniquely as $xL_{\rm lin}(a)$ and $yI_{\rm lin}(c)$ using surjectivity and injectivity of the linear isomorphisms on geometric points. The alignment identities show that the two conjugated points are the images of those for $t,a,c$. The equality of the torus quotient maps carries the shift to the target. Cancel the affine point maps to obtain the original correspondence. Compatibility of scalar extension with the chart maps now gives `related` on rational pairs.

The adjoint square transports a full regular centralizer model along the source automorphism in either direction. Since this also works over the algebraic closure, `strong` transports strong regularity by lifting a geometric source match, even if no rational match exists. For paired auxiliary lifts, `rows` identifies membership in the two row domains and `locus` identifies rational source loci via $L$. The linear isomorphism is a closed immersion, so `LeviMatching.twistDet_of_aligned` and descent of both determinants give `det`.

## Fixed source

When $L$ is `ChartIso.refl`, the two loci are equal as sets. In `Transition.normalization_of_aligned` this supplies the geometric conditions and the determinant equality in `Transition.Normalization`. The remaining inputs are the change of the relative factors by the ratio of the two transition weights and agreement up to the transition weight at one linked pair if such a pair exists. This criterion leaves the construction of the alignment and these factor comparisons explicit.
