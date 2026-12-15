# Extending the half-angle test to a real cover

For a covering homomorphism $p:E\to\mathrm{GL}_2(\mathbb R)$, `PolarSection.nonempty` applies `exists_polarSection` from `KPArchPolarChart`. Given such a section $\sigma$ and a multiplicative character $\chi$ of the kernel into $\mathbb C$, `PolarSection.transfer` sets
$$
 F(e)=\chi(e\sigma(p(e))^{-1})\,\texttt{halfTransfer}(f,p(e))
$$
when $p(e)$ belongs to `polarDomain`, and $F(e)=0$ elsewhere. This formula comes from writing each element over the domain as a kernel element times the section. `transfer_mul` proves $F(ke)=\chi(k)F(e)$ by this factorization. The choice of character determines the equivariance convention.

For a topological group $E$, continuous $f$ and unitary $\chi$, `continuous_transfer` proves continuity. Within the open domain the kernel element varies continuously in the discrete fiber. On the rest of the positive component the numerator of the half-angle weight vanishes. The absolute value of the scalar transfer therefore bounds the extension by a continuous function vanishing at the point. The negative determinant locus is open and the extension vanishes throughout it. For a surjective cover with finite kernel and Hausdorff domain, `hasCompactSupport_transfer` uses `Global.isProperMap_groupHom_of_finiteKernel` to pull back the compact bound on the scalar support.

`transfer_lift` evaluates the extension on the chosen section. For bi-orthogonally invariant input, `integral_triangle` and `integral_elliptic` then give the normalized identities of `integral_triangle_halfTransfer` and `integral_elliptic_halfTransfer` with the target evaluated on that section. This uses the membership results of `KPArchPolarChart` on the integration sets. The identities do not compare this section with a separately prescribed lift of conjugacy classes.
