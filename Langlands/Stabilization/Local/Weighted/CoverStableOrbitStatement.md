# Stable orbital integrals and central coverings

`CoverStableOrbitLaws` gives the two equalities of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.3.5, pp. 351–352, by evaluation on tests. Use the two ordinary group charts with trivial characters. In these coordinates `stableValue` sums the discriminant-normalized `Source.normalized` forms over a finite transversal of the rational orbits of a regular stable class. `stableAC` evaluates the analogous sum on an almost compact test, using the height slice at each representative. The lemma quantifies over every such transversal. The intended application is to the quasi-split case of III.3.5.

For a regular $a$ in the star chart, $p=q(a)$ regular, and $\varphi$ the averaged restriction of a supported compact test $f$, the first assertion is

$$S^{G_\star}(a,\varphi)=S^G(p,f).$$

For a fixed central translate $p=zq(a)$ regular and an almost compact extension $f$ of $\varphi$ with $f(wq(x))=\varphi(x)$ for every central coordinate $w$ and star chart point $x$, the second assertion is

$$S^{G_\star}(a,\varphi)=S^G(zq(a),f).$$

The conditions on the chart are `RegularPassage` for the ordinary formulas, including the discriminant and quotient measure comparisons, and `StableChart` for geometric lifting and stable saturation. Both source measure systems are coherent. The neutral centralizer of each regular point in the lower chart must give the full rational centralizer. The finite representatives $U$ concern the image of the covering including the central factor. The statement assumes the transversals and the specified test correspondences. It concerns the regular stable sums themselves and does not assert existence of these data or the resulting isomorphism on stable unipotent distributions.
