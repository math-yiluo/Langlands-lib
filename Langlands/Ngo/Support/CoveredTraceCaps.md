# Cap operators on a quotient of a product

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.2, constructs the cap product from the smooth action trace. The remark on printed p. 132 proposes using the product formula for the freeness result of §7.5. `CoveredTraceCapsStatement` derives the tensor and invariant space comparison in the following scheme case.

Let $K$ be separably closed of positive characteristic different from $\ell$, and set $F=\overline{\mathbf Q}_\ell$. Let a proper group $G$ act by $a$ on a proper $K$-scheme $M$. Take $D$ on $H^*_c(G,F)$ as in `IsGroupCapTrace`, using a product $L=G\times G$ with projections $p,q$ and integration along multiplication. This normalization includes smoothness of $G$ of relative dimension $d$. The parameter space for $D$ is $W=H_c^{-1}(G,F(d)[2d])$.

`HasTranslationCover` requires proper schemes and a diagram

$$
G\times Y\simeq Z\xrightarrow{r}U\xrightarrow{f}M
$$

with $r$ finite étale surjective and $f$ a finite universal homeomorphism. A finite group $\Gamma$ acts on $Z$ by automorphisms over $U$, with $\sigma_h\circ\sigma_g=\sigma_{gh}$ and `ProEtale.IsGaloisAction` for $r$. Each automorphism has components given by a translation on $G$ by a $K$-point and a proper endomorphism of $Y$. The composite $fr$ is equivariant for left multiplication on the first factor and $a$, on all scheme points.

Let $c\colon H\otimes A\to A$ be a morphism of bounded constructible complexes on the point. `RealizesActionTrace` requires an isomorphism from $A$ to the compact direct image of the unit on $M$, and a proper product $N=G\times M$ with projections $u,v$. For every trivialization $t$ on $G$ and identification $e\colon H_c^{2d-1}(G,F)\simeq W$ satisfying `IsFiberHomologyEquiv`, require an integral $J$ normalized by `IsProductIntegral` in coordinates $(u,a(u,v))$. For each $w\in W$ there must be one class $\alpha\colon\mathbf 1[1]\to H$ whose degree $-1$ operator via $c$ is, in every degree and under the given comparisons,

$$
x\longmapsto J\big(u^*(e^{-1}w)\smile v^*x\big).
$$

Under these hypotheses `TranslationCapComparison` holds for $c$ and $D$. Thus the cohomology of $A$ identifies with the fixed space of a tensor product with first factor $H^*_c(G,F)$, with the prescribed translation form of the action, and the classes realizing the generators act there by $D_w\otimes 1$. The theorem leaves the construction of the scheme cover and the comparison of the geometric cap with the action trace as hypotheses.
