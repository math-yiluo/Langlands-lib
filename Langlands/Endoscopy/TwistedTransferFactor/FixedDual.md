# The dual coordinate of the fixed torus

`FixedDualStatement` identifies restriction to the cocharacters of the fixed subgroup as a surjection on complex dual points. Two points give the same restriction exactly when they differ by twisted conjugation in the dual torus. A point has Galois-stable twisted conjugacy class exactly when its restriction gives a unique Galois-fixed dual point.

## Coordinates

For a commutative group scheme $T/F$ with automorphism $\theta$ and a field extension $K/F$, write $Y=X_*(T_K)$ and $S=\ker(\theta-1)$. Dual points are homomorphisms from the respective cocharacter groups to $\mathbb C^\times$. The statement uses this definition for arbitrary commutative group schemes. For tori split over $K$, it gives the usual complex dual tori when $S$ is also a torus split over $K$.

`FixedTorus.restrict` is precomposition with $X_*(S_K)\to Y$. The twisting convention in the fibre formula is

$$t(x)=s(x)\,v(\theta_*x)/v(x).$$

`GaloisModuloTwist` requires this relation between $s$ and $x\mapsto s(\sigma x)$ for every $\sigma\in\operatorname{Aut}(K/F)$. It is equivalent to the analogous condition with $\sigma^{-1}$ because the quantified group is closed under inverses.

## Origin and scope

Kottwitz and Shelstad use the image $s_{T,\theta}$ in the dual of the fixed torus in §§3.3–3.4. The coordinate description follows by identifying the cocharacters of the full fixed kernel with $\ker(\theta_*-1)$ and extending complex characters from subgroups. It supplies a criterion for descent of the chosen representative. Checking Galois stability from an endoscopic datum is a separate question.

## Sources

- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§3.3–3.4, p. 7, the dual torus identification and the point used in the first term.
