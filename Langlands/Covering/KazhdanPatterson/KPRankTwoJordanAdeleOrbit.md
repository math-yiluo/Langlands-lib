# The Jordan orbit over the adèles

This is an internal extension of the rank-two Jordan section test used in the idèle cutoff formula. The additive parameter must range over all adèles to apply the adèlic cutoff limit.

Write $R$ for the rational embedding in the determinant-norm-one group and $U(x)$ for the upper shear with entry $x$. The map `jordanAdeleOrbit` for $a\in F^\times$ is
\[
 (x,k) \longmapsto k^{-1} R(aI) U(x) k,
 \qquad x\in\mathbb A_F,\quad k\in K,
\]
where $K$ is `jordanCompact`. This parametrization includes the scalar at zero. The shear is continuous and additive, so $U(x)^n=U(nx)$. The conjugation formula for `jordanSection` sends $U(1)$ to $U(t)$ for an idèle $t$. Since the scalar commutes with the section, the displayed map at $(t,k)$ agrees with the conjugation used in `ordinaryJordanTest`.

To see that inverse images of compact sets are compact, keep $k$ as a second coordinate. From an orbit value $g$ recover $x$ as the upper-right entry of $R(aI)^{-1}kgk^{-1}$. This continuous recovery maps the product of a compact set and $K$ onto a compact set containing the inverse image, which is closed. More generally, a compactly supported test on any space projecting continuously to the group pulls back along any lift of this parametrization to a compactly supported function. Its support lies in the closed inverse image of the projection of the original topological support. Applying this to the identity projection gives the compact support of `ordinaryJordanAdeleTest`, and continuity follows by composition.
