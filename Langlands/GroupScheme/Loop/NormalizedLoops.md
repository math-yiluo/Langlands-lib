# Geometric loops and normalization of the cover

Fix a field $K$, put $R=K[[t]]$ and $L=K((t))$, and let a group $W$ act on a finite $R$-algebra $C$ and an abelian group $X$. Suppose $G$ is an affine group scheme over $R$ with a comparison $j$ to the fixed Weil point functor of these actions. Assume $j$ is an isomorphism on $L$-algebras.

`genericTestIso` identifies the punctured disc over the ground field with the spectrum of $L$ over $R$. Its underlying morphism is the identity. Applying points gives the multiplicative equivalence `loopCoefficients` from geometric loops to $G(L)$. The homomorphism `weilLoop j` then applies $j_L$.

`Langlands.GroupScheme.Loop.NormalizedLoopsStatement` asserts that `weilLoop j` is bijective and takes the loop of a section $x$ to the restriction of $j_R(x)$. Suppose also that an affine group scheme $H$ represents the fixed Weil functor for the normalized cover, with presentation $d$. Let $f:G\to H$ be reconstructed from `normalizedComparison`. For a geometric loop $u$ of $G$ and a section $y$ of $H$, the image of $u$ under $f$ equals the loop of $y$ precisely when the restriction of $d_R(y)$ is the pullback of `weilLoop j u` along normalization.

This derives the loop comparison needed for the kernel calculation in Ngô §3.9.3 from the definition of the normalized model comparison. No smoothness or connectedness is needed for these identities.
