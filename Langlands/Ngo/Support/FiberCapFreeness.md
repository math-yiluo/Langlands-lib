# Exterior action on the compact cohomology of a projective fibre

`Langlands.Ngo.Support.FiberCapFreenessStatement` formulates a step toward
Proposition 7.5.1 of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS **111** (2010), pp. 122–123, using the homology complex
and action trace of §§7.4.1–7.4.2 on p. 117.

Let $G$ be a commutative, smooth proper, geometrically connected group of
dimension $d$ over an algebraically closed field of positive characteristic
different from $\ell$. Let $X$ be a proper scheme with an ample line bundle
and an action of $G$ whose scheme stabilizers at rational points are finite.
Assume that for every ample line bundle on $G$ some trivialization of $(1)[2]$
gives a nonzero $d$th cup power of the first Chern class.

Put $F=\overline{\mathbf Q}_\ell$, $W=H^{-1}(g_! F(d)[2d])$ for the structure
map $g$ of $G$, and $E=\bigwedge_F W$. For any finite type separated product
presentation $Z$ with projections $p,q$ to $G,X$, write $m$ for the action.
The assertion gives a trivialization $t$ of the shifted Tate source on $G$
and its comparison $e:H_c^{2d-1}(G,F)\simeq W$ as in `IsFiberHomologyEquiv`.
It gives the product square with projections $p,m$, smoothness and properness
of $m$, a comparison of Tate sources compatible with trace, and an integral
$J$ along $m$ for the transported trivialization.

The direct sum $M=\bigoplus_n H_c^n(X,F)$ admits a free $E$-module structure
extending its scalar action. Write $u$ for `properTotalEquiv` on $X$ and $k$
for `compactIncl` on $G$ in degree $2d-1$. The action satisfies

$$u(\iota(v)x)=J\bigl(p^*k(e^{-1}v)\,q^*u(x)\bigr).$$

Every generator sends the degree $n$ summand into degree $n-1$.
The statement concerns the exterior algebra on homological degree one.
It leaves the full Pontryagin product comparison and the ample nonvanishing
input separate.
