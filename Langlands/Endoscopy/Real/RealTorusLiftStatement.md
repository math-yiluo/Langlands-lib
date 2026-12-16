# Lifting the elliptic torus in even orthogonal coordinates

This is a derived coordinate calculation for the stable real discrete setting of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1 (`agikms-2410-13504-v3-pdf`). It uses the half-sum formula on the complex subgroup and the equivariance problem from Kaletha–Mezo, §5.2, Lemma 5.2.2, p. 34 (`kaletha-mezo-2605-06922-v1-pdf`). The lift here prescribes the swap on every hyperbolic pair at $j$. Identifying that choice with a lift obtained from pinned root vectors and specified $\chi$-data is a separate issue.

Write $n=m+1$. `EllipticLGroup m` is the semidirect product of $T=(\mathbb C^\times)^n$ by $W_{\mathbb R}$, where $j$ acts by inversion and $\mathbb C^\times$ acts trivially. `ellipticOuter` inverts only the last coordinate on $T$ and fixes the Weil group. Put $\rho=(m,m-1,\ldots,1,0)$. This is the half sum of the positive roots $e_i-e_l,e_i+e_l$ with $i<l$, since each such pair contributes $e_i$ to the half sum. For $m=0$ the root sum is empty.

`RealTorusLiftStatement` asserts that for a sign character $\chi$ with $\chi(j)=(-1)^n$ there is an injective group homomorphism
$$
f:T\rtimes W_{\mathbb R}\longrightarrow \mathrm{SO}_{2n}(\mathbb C)\rtimes_\chi W_{\mathbb R}
$$
over $W_{\mathbb R}$, equivariant for `ellipticOuter` and the specified orthogonal outer action. `IsEllipticLift` prescribes the standard action of $f(t,w)$ on the $i$-th hyperbolic pair. First act by the two-dimensional induction of $(z/\bar z)^{\rho_i}$ at $w$, then by $\operatorname{diag}(t_i,t_i^{-1})$. In particular $f(1,j)$ acts in the standard realization by $n$ swaps, giving the indicated determinant sign. The assertion is about this formula for group elements. `IsEllipticLift.continuous_apply` proves that it gives continuous orbit maps in the standard realization, using the product topology on $T\times W_{\mathbb R}$, continuity of the characters and local constancy of the parity of $w$.

## The factorization proved in this module

For nonnegative integral $b$ the section `ellipticSection b` at $zj^e$ has torus coordinates $((z/\bar z)^{b_i})_i$. The inversion action absorbs complex conjugation and the extra factor $-1$ in the Weil product has trivial image. The torus coordinates are continuous. For $k_1>\cdots>k_m>0$ put $\lambda=(k_1,\ldots,k_m,0)$. Induction from the final position gives $\lambda_i\ge\rho_i$ in `torusRho_le`, so `shiftedSection k` with $b=\lambda-\rho$ subtracts exactly. Its final character is trivial, hence the section is fixed by `ellipticOuter`.

For any lift satisfying the formula, `IsEllipticLift.weights` multiplies the two characters in each coordinate to recover the original exponent $\lambda_i$. The equality uses both possible parities of the Weil element. `IsEllipticLift.factor` applies special conjugacy for equal coordinates and the transporter comparison in `orthogonalSection`. It obtains the conjugacy of the original section and the composite in the L-group itself. Finally `RealTorusLiftStatement.of_stable` uses the lift assertion, discriminant constraint and torus normal form with their block hypotheses to give this factorization for a stable real L-parameter with finite dual centralizer. Equivariance and invariance of the shifted section give a representative fixed by the outer automorphism.
