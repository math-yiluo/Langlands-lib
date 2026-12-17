# The compact chart for mixed unitary transfer

Use the real twisted space of $G=\operatorname{Res}_{\mathbf C/\mathbf R}GL_N$. Its signed twist `theta` is `Langlands.Endoscopy.glTwist` for complex conjugation, with $J_{j,N-1-j}=(-1)^j$ in zero-based indices. Thus $J$ is unitary and $J^2=cI$ with $c=(-1)^{N-1}$. Use $\delta=kJ^{-1}$ for unitary $k$. Write $z$ for the eigenvalues of $k$. `Regular` requires unit modulus and pairwise distinct squares. There is no choice of a half circle and no exclusion of the norm eigenvalue $-1$.

## Norm and orbits

`CompactChartStatement` states four matrix assertions, with the following derivation. They are targets in this module.

1. `square` computes $\delta\theta(\delta)=c k^2$. Indeed for $X=\delta J$ the product is $cX(X^*)^{-1}$. Hence `normTuple` is $y_i=c z_i^2$. This also gives the endoscopic norm in the first $GL_N$ coordinate. In Waldspurger's sesquilinear model take $\nu=-1$ to make the pinned form matrix $J$ with our indexing. The form of $\delta\tilde\theta$ has matrix $(\delta^*)^{-1}J=k$. The relation in §1.9 then reads $z_i/\overline z_i=(-1)^{N+1} y_i$. Equivalently the projection of each induced diagonal torus to its coinvariants is $t\mapsto t/\bar t$ in coordinates for which the pinned form has been diagonalized. The central sign survives the change of coordinates.
2. For fixed ordered $z$, `diagonalizes (square δ) (normTuple z)` is equivalent to a unique tuple of signs giving a real twisted representative `chart` of the signed diagonal. Twisted conjugation acts on $X$ by $X\mapsto g^{-1}X(g^*)^{-1}$. Diagonalize the square first. In these coordinates $X=\operatorname{diag}(z_i^2)X^*$, so $X$ commutes with $\operatorname{diag}(z_i^2)$ and is diagonal by distinctness. The remaining ambiguity on each $X_{ii}/z_i\in\mathbf R^\times$ is division by a positive norm. Thus there are $2^N$ rational classes in this stable fibre. For a specified $k$ a unitary diagonalization yields the given $z$ itself. The factor for that orbit enters once.
3. At a compact diagonal representative the full real twisted centralizer is the diagonal circle product. Commutation with the square forces diagonality and the stabilizer equation then forces unit norms.
4. For $N=a+b$, `Same` tests ordinary complex conjugacy of diagonal matrices. If the concatenated tuple is conjugate to $y$, there is exactly one `Shuffle a b` assigning its entries to the two factors up to `Same` in each. Conversely such a shuffle gives the conjugacy. Simple spectrum identifies the eigenlines and sorting the source indices within each block gives the representative. These are the $\binom Na$ matching stable classes in torus coordinates, since each tuple of unit eigenvalues is realized on the diagonal in a signature basis of the corresponding quasi-split unitary group. This counts neither a choice of positive lines within either group nor a permutation of identical group factors as extra multiplicity. The embedding distinguishes the blocks even when $a=b$.

The matrix assertions also make sense in size zero with natural subtraction in $c$. Applying the class description in abstract twisted endoscopy requires identifying that notion of norm and stable conjugacy with these matrix coordinates. The Lean statement works directly with the matrices.

## Weights

`Datum a b` takes both sizes positive. Each `Discrete` weight is a strictly decreasing list of integers of parity $n-1$ in its size $n$, twice the compact Cartan Harish-Chandra parameter. For real discrete parameters these are the exponents of $w/|w|$ on $W_{\mathbf C}$ in the untwisted standard image. The embedding characters are $(w/|w|)^e$ and $(w/|w|)^f$, with signs $\kappa_1=(-1)^e$ and $\kappa_2=(-1)^f$ on $-1$. The two image signs $(-1)^{a-1}\kappa_1$ and $(-1)^{b-1}\kappa_2$ are opposite. This reads the second branch of Mok's display on p. 21 as $N_1\not\equiv N_2$ in place of the printed $N_2\not\equiv N_2$, in agreement with the two restrictions in Waldspurger §1.8 after ordering the minus and plus blocks. This concerns a product datum. No simplicity condition on a global parameter is involved.

`weights` concatenates $l+e$ and $h+f$, and `Ordered` specifies their strictly decreasing rearrangement $m$. Opposite parity prevents ties across the blocks. In particular the exponent of a character of $U(1)$ is half its untwisted angular exponent. With $r_j=N-1-j$, $2\rho_j=N-1-2j$ and $A_v(z)=\det(z_i^{v_j})$, `closed` is the proposed expression

$$
 (-i)^{\sum_j 2\rho_j m_j}(\prod_i z_i)^{N-1}\frac{A_m(z)}{A_{2r}(z)}.
$$

The phase uses the inverse eigenvalues $(-i)^{2\rho_j}$ of the signed antidiagonal in an alternating order. The denominator comes from $\prod_{i<j}(z_i/z_j-z_j/z_i)$ by Vandermonde. These definitions specify a function, with no assertion here about transfer or a spectral normalization.

## Sources

* AGIKMS, §1.4 p. 18 and Appendix E.2–E.3 pp. 197–199, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. The signed twist and the product comparison motivate the calculation.
* Mok, §§2.1 (2.1.10) and 2.4 pp. 20–21, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`. These give the embedding and the twisted data.
* Waldspurger, *Les facteurs de transfert pour les groupes classiques, un formulaire*, §§1.2–1.4, 1.8–1.9, unitary base change, `waldspurger-0911-1615-formulaire`, SHA-256 `d2d191ac04c9a231502a7cb37ed8581961e152780a1ea7659a08c1ab75129764`. We use the conjugacy and matching conventions. The proposed phase is an independent specialization and uses no numerical transfer factor from §1.10.
