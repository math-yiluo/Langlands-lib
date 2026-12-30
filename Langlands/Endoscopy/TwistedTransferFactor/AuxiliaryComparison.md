# The dual comparison for a z-pair

`AuxiliaryComparisonStatement` gives the comparison cocycle for an endoscopic matrix datum $D$, a z-pair homomorphism $f$ and two compatible torus sections. Let $U$ be the subgroup of the endoscopic extension acting by the prescribed action on a small dual torus $i$. With $p:U\to W$ the projection and $e$ the inclusion in the ambient L-group, the two sections $g_H,g_G$ give coordinates $r,s$ by

$$f.\xi(x)=k_H(r(x))g_H(p(x)),\qquad e(x)=k_G(s(x))g_G(p(x)).$$

There exist such coordinates, and there is a unique $b$ with $b(p(x))=[r(x)^{-1},s(x)]$ for all $x\in U$. This $b$ is continuous and is a cocycle for the quotient action.

The smaller torus is given as characters of an additive group with values in $\mathbb C^\times$. Its image must lie in the kernel of the endoscopic projection and be self-centralizing there. The orbit maps must be continuous, and each Weil element must admit a lift with the required conjugation. The endoscopic extension is assumed $\sigma$-compact and the Weil group Hausdorff and Baire. Each `DualSection` supplies a topologically embedded larger torus as in `RatioTorus` and a continuous section acting on it compatibly with the smaller torus. Their common action makes the anti-diagonal stable. The theorem uses these inputs and does not construct pinned torus embeddings or identify the quotient with a lattice model.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 43–45, the replacement for the comparison of embeddings in the case of an auxiliary z-pair, through the formula for the cocycle on the dual of the pullback torus.
