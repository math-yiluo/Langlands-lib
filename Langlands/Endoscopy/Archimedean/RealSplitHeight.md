# The real group height and the height in a twisted chart

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, IV.1.1, pp. 425–426, the ordinary group height is projected to the fixed space and the height on the twisted space has an arbitrary value at a chosen origin. The invariant character formula on p. 426 motivates the following formulation for any connected reductive group over $\mathbb R$ with affine underlying scheme and automorphism $\theta$ of finite geometric outer order.

For a twisted split center $i:C\to G$, `IsSplitHeight C h` requires
$$
 \langle\chi|_C,h(g)\rangle=\log |\chi(g)|
$$
for all real points $g$ and all $\theta$-invariant rational characters $\chi$. `RealSplitHeightStatement` gives existence and uniqueness of this map to $\mathbb R\otimes_{\mathbb Z}X_*(C)$. It is additive under multiplication, unchanged by $\theta$, and takes $i(\nu(t))$ to $\log|t|\otimes\nu$ for every cocharacter $\nu$ and real unit $t$.

For any base value $b$ in the same vector space, evaluating $b+h(g)$ on any finite list of invariant characters gives `WeightedReal.realHeight` with shifts obtained by evaluating $b$. The characters in the list need not be independent. For every linear coordinate isomorphism to `PW.RealCoordinates n`, the group map in those coordinates is continuous. After inclusion in the complexification, the coordinate maps of $h(g)$ and $b+h(x)$ uniquely specify a `Height` for `rationalTwist θ`. In particular this supplies both covariance laws used by `Height.twist`. The right law uses $x\cdot g=x\theta(g)$ in the chosen chart. The choice of $b$ here is for one chart. Compatibility between different Levi charts is a separate issue.
