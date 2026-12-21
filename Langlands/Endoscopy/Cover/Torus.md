# The pseudo-universal cover and finite covers of a torus

Let $T$ be a torus over $F$ with separable closure $K$. `TorusPoints` is the group of affine $F$-points with the regular-function topology of `Langlands.GroupScheme.AffinePointTopology`. Put $S=T(F)$, $\Gamma=\operatorname{Gal}(K/F)$ and $\rho=$ `LocalDuality.torusAction` on geometric cocharacters. The analytic dual is $\widehat T=\operatorname{Hom}(X_*(T),\mathbb C^\times)$ with inverse precomposition. Write $Z$ for `TwoCocycle ρ`, the **discrete group of normalized locally constant two-cocycles**, and $Z^\vee$ for its Pontryagin dual. `torusKernelMap` precomposes characters with pullback along `LocalDuality.torusToFundamental` from `Langlands.Endoscopy.LocalDuality.FundamentalClasses`.

## Classical inputs

The application uses the local Weil projection $q:W_F\to\Gamma$. The statement works for any topological group $W$ and continuous homomorphism $q:W\to\Gamma$ satisfying the following explicit inputs with the given $L$.

* `IsOrdinaryTorusLLC` requires a multiplicative surjection $L$ from continuous ordinary one-cocycles to continuous complex characters of $S$. Its fibers are the classes modulo principal cocycles. A cocycle corresponds to a unitary character exactly when its image lies in a compact subset of $\widehat T$. This is ordinary torus Langlands duality, in the normalization of Kaletha, Appendix B and Lemma B.1, pp. 73–74. The formulation is relative to the supplied ordinary correspondence.
* `BoundedCochainLifting` requires that every $t\in Z$ admit a continuous bounded cochain $b:W\to\widehat T$ with $b(wv)=b(w)\,{}^{q(w)}b(v)\,t(q(w),q(v))$. This is the bounded cochain lifting result of Kaletha, Lemma 2.2.1, p. 12, applied to $t^{-1}$. The negative differential is $d=-\partial$ in additive notation. Neither this lifting result nor ordinary torus Langlands duality is proved here.

## Construction

`BoundedPairs` is the group $A$ of such pairs $(t,b)$ and `negativeDifferential` is $d(t,b)=t$. `kernelCocycle` forgets the trivial first component on $\ker d$. `unitaryCorrespondence` restricts $L$ to these bounded cocycles with values in circle characters. The pullback model of `Langlands.Endoscopy.Cover.DualPullback` gives

$$P=\{(s,\lambda)\in S\times\operatorname{Hom}(A,S^1):\lambda(1,z)=L(z)(s)\text{ for all bounded cocycles }z\}.$$

This is `UniversalTorusCover`. The topology on the ambient character group is pointwise convergence, using discrete $A$. The equations force triviality on coboundaries and prescribe the restriction on the ordinary subgroup by evaluation. `universalTorusExtension` has projection to $S$ and kernel map $\kappa\mapsto(1,\kappa\circ d)$. `torusExtension` pushes it out by $x:Z^\vee\to\mu_n(\mathbb C)$, retaining the entire group of $n$th roots. Write $u$ for the map from $P$ to that pushout.

## Statement

`TorusCoverStatement` asserts that `torusKernelMap` is bijective, identifying the kernel with the pseudo-fundamental group of Definition 2.1.1. Under the two inputs, $P$ is a locally compact Hausdorff topological group and its extension is topologically short exact. Every finite pushout with $n>0$ is topologically short exact with covering projection. There is a unique $t$ representing $x$ by $x(\kappa)=\kappa(t)$, and $t^n=1$.

`TorusCorrespondenceAt` gives a bijection from classes of continuous cochains $c$ with $dc=t$ to genuine continuous complex characters $\theta$ of the finite pushout. For **every** bounded pair $(t,b)$ there is an ordinary cocycle $z$ with $c=bz$, and

$$\theta(u(s,\lambda))=\lambda(t,b)L(z)(s).$$

It also gives a bijection from these genuine characters to dual-torus conjugacy classes of continuous homomorphisms to the twisted L-group over $q$, carrying this character to the class of $w\mapsto(c(w),q(w))$. The product in `TorusLGroup` uses $+t$, as in (2.2.2).

These constructions and the statement specialize T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.1 Definition 2.1.1 and (2.1.1), §2.2 (2.2.1), Proposition 2.2.2, (2.2.2) and Corollary 2.2.4(3)–(4), pp. 10, 12–14. The evaluation model retains the cocycle label and imposes the ordinary character equations before quotienting by coboundaries. Source `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
