# Central translation of the source orbital forms

Arthur, *A stable trace formula III*, §5, proof of Lemma 5.1 (pp. 63–70, especially pp. 64–65 and 69–70), works on a fixed height modulo central periods and translates the unipotent distributions by central points. This module proves the pullback and support properties of `sourceOrbitForm` on the nonarchimedean source. These are geometric inputs for the reduction to a finite family of orbital forms.

## Pullback

Let $X$ be a `SourceSpace` with `Geometric.SourceCentre` $C$, period subgroup $Z$ and central character $\zeta$. For any $k$ in `centralPoints X.G`, the linear endomorphism `sourcePull` of `C.compactTests` sends $f$ to $x\mapsto f(kx)$. If the support is contained in $ZS$ for compact $S$, continuity of multiplication and centrality of $k$ give support of the pullback in $Z(k^{-1}S)$. Centrality also preserves the compact open subgroup giving bi-invariance and the prescribed equivariance under $Z$. Compactness of each height fibre in $Z$, part of $C$, therefore implies almost compactness by `mem_ac_of_hasCompactSupportModulo`.

Use `CentralTranslation.Measures` for every central point. At the height $h(kp)$, pulling back the sliced function gives the slice at $h(p)$ of the pulled-back function. Indeed $h(kx)=h(kp)$ exactly when $h(x)=h(p)$ because both heights shift by the same linear term. `sourcePull_slice` descends this identity to the invariant quotient. Composition of central pullbacks then yields `sourceOrbitForm_pull`,
\[
  J_{kz,j}(f)=J_{z,j}(\operatorname{sourcePull}(k)f),
\]
for the forms attached to a basis of `sourceOver X {1}`. No restriction on the height of $k$ is needed.

## Valuation classes

`sourceCentralChart` restricts the ordinary valuation height to the full group of central points. By `rationalCenterComparison` this group is the abstract centre of the rational points, closed as the intersection of the equalizers of left and right multiplication. `compact_central_valuation_kernel` now gives compactness of the restricted kernel.

`sourcePeriodGroup` is the inverse image of $Z$ in the full central group. `sourceHeightClass` records the valuation height of any group element modulo the image of this period group. For identity twist, `ordinaryLogEquiv_height` carries the source height to the valuation height. If $f$ is supported on a class $q$ and the class of $z$ differs from $q$, every point of the slice at $h(z)$ lies outside that support. The entire slice is zero, hence its invariant class and all $J_{z,j}(f)$ vanish (`sourceOrbitForm_support`). No spectral action or density is assumed in this calculation.
