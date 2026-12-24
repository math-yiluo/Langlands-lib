# Real group covers from the admissible torus

`Langlands.Endoscopy.Cover.RealGroupStatement` gives the descent in Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Corollaries 2.9.5 and 2.9.6, p. 44. The classical covers are those of Adams and Vogan, *L-Groups, Projective Representations, and the Langlands Classification*, Amer. J. Math. **114** (1992), (5.3) and (7.11), pp. 70 and 96–97. The result is formulated on point groups with the classical presentation and character inputs specified below.

## Presentations and character input

Use the real Galois group, a topological group with a continuous homomorphism $q$ to it (the real Weil projection in the application), and equivariant maps of integral modules
$$N\xrightarrow{f}M\xrightarrow{p}Z,\qquad pf=0,\quad p\text{ surjective}.$$
These represent $X_*(T_{\rm sc})$, $X_*(T)$ and $\pi_1(G)$ for the admissible torus. Write $U,T,G$ for the point groups and $H$ for $G_{\rm sc}(\mathbb R)\rtimes T$. Use `TorusPresentation` with topologically exact row $U\to H\to G$ and continuous projection to $T$ and section. The groups $H,T$ are locally compact Hausdorff and $G$ is Hausdorff. Use ordinary torus inputs `TorusInput` on $T,U$ and a continuous splitting $\sigma$ on the full family with the projection and evaluations of Construction 2.3.1. Assume centrality of the resulting presentation extension $E$ as in `PresentationStatement`.

The classical extensions $D$ on $T$ and $B$ on $G$ have Hausdorff total groups $A,X$ and are topologically exact with discrete kernels $M_\Gamma,Z_\Gamma$. The group $A$ is abelian and $B$ is central. `RealPresentation` supplies the open quotient homomorphism
$$d:A\times_T H\longrightarrow X$$
over $H\to G$, taking the period of $m$ to the period of $p(m)$. This is the classical map obtained before absorbing the torus kernel change into the middle term of the last exact sequence on p. 44.

Use `IsAdamsVoganFamily` on $A$ as in `RealTorus`. For each $u\in U$ assume there is a lift $(a,i(u)^{-1})$ in $\ker d$, where $i:U\to H$ is the inclusion of the relation. For every bounded parameter with type pulled back from $Z$, its projective character on $a$ must equal the ordinary character on $u$ for the restricted cochain whenever this cochain is an ordinary cocycle. This states the restriction compatibility on the classical side explicitly. It involves neither the desired map on $X$ nor the evaluation cover. The analytic construction of $d$ from universal covering Lie groups and this character normalization are inputs.

## Conclusion

The group extension $R$ is the pushout of $E$ along the dual of the central pair map $t\mapsto(p^*t,1)$, as in `QuasiSplit`. `RealGroupAt` gives a continuous torus map over $T$ with evaluation the compact part of each projective character on bounded parameters. It gives a unique continuous group comparison satisfying `RealComparison` and the formula on $A\times_T H$. That formula applies the torus map in the first coordinate, retains the second, passes to the presentation quotient, and changes kernel to obtain $R$. In particular the map on $X$ is injective, lies over the identity of $G$ and acts on the kernel by `realKernelMap`. The compact extension and every finite character pushout are topologically identified with the corresponding pushouts of $B$. Injectivity here makes no assertion about the subspace topology on the image.
