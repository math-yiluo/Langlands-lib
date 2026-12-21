# Relative cap product for a smooth group action

Fix a field $k$ of positive characteristic different from the prime $\ell$. Let $S$ be separated of finite type over $k$. Let $g:H\to S$ be a smooth group scheme of pure relative dimension $d$, acting on $f:Y\to S$. Take product coordinates $p:W\to H$, $q:W\to Y$ over $S$. The total spaces $H,Y,W$ are assumed separated of finite type over $k$. In Lean `relativeStructure` bundles the maps to $S$ over $k$, and the cartesian square is in the category of schemes over $k$.

Write $m:W\to Y$ for the action, $T=\mathbf 1_W(d)[2d]$, $\Lambda_g=g_!\mathbf 1_H(d)[2d]$ and $C_f=f_!\mathbf 1_Y$. `RelativeCapStatement` asserts that $m$ is smooth of pure relative dimension $d$, that $(p,m)$ are also product coordinates, and that there is a unique morphism `IsRelativeCap` describes. Its formula is
$$
\Lambda_g\otimes C_f\xrightarrow{K_q}f_!q_!T\xrightarrow{D}f_!m_!T
 \xrightarrow{f_!\operatorname{Tr}_m} C_f.
$$
Here $K_q$ is the product isomorphism with the trace-compatible comparison on the Tate source. The middle isomorphism $D$, called `relativeTransfer`, comes from compact composition for $fq=fm$.

More precisely, `InActionCoordinates` exhibits an automorphism $e$ of $\Lambda_g\otimes C_f$ with $K_m e=D K_q$ for all normalized comparisons. The cap morphism equals $(\operatorname{Tr}_g\otimes\mathrm{id})e$ followed by the left unitor. If $m=q$ it equals the first-factor trace itself, with this same unitor.

This is the construction of Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 117, §7.4.2. Smoothness and the change of coordinates only need the group action. The statement treats arbitrary group schemes satisfying the indicated hypotheses and does not assert the exterior algebra or module identities of the following sections.
