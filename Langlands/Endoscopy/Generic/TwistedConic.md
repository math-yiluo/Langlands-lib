# Conic vanishing for the descended twisted character

`TwistedConicStatement` applies the ordinary conic separation argument to the descent of a twisted trace. Work over a nonarchimedean local field $F$ with a unitary additive character $\psi$. Let $M,Y$ be finite-dimensional spaces with their module topologies. Use Borel additive Haar measures on $Y$ and $M\times Y$ and symmetric nondegenerate forms $\beta,B$ satisfying
$$B(z,(0,y))=\beta(z_2,y).$$
Let $G,H$ be totally disconnected locally compact Hausdorff groups with two-sided Borel Haar measures $\mu,\nu$. Assume $G$ acts on $M\times Y$ by continuous linear maps preserving $B$ and a continuous map $\chi$ to a Hausdorff space. Take a continuous automorphism $\theta$ of $G$ fixing the image of a continuous injective homomorphism $\iota:H\to G$ pointwise.

Use the following local data.

* The open partial homeomorphisms $q,e$ from $M\times Y$ to $G$ satisfy `MixedTranslation F q e`, and $e$ is equivariant for conjugation whenever both coordinates lie in its source. The open partial homeomorphism $f$ from $Y$ to $H$ takes zero to one.
* For $g:M\to G$ there is a product chart $r(x,h)=g(x)\iota(h)$ at $(0,1)$, and $q(x,y)=g(x)\iota(f(y))\theta(g(x))^{-1}$ on its source, which projects into the source of $f$. The map $x\mapsto g(x)\theta(g(x))^{-1}$ is injective near zero.
* On an open conjugation-invariant neighborhood $V$ of one in $H$, the bilinear operation $P$ on Schwartz–Bruhat tests satisfies `IsTwistedPush` and `TwistedFibers` for a nonzero real factor $\delta$. Fix a test $v$ on $G$ of mass one.

Let $\pi$ be irreducible admissible over $\mathbb C$, let $A$ be a linear endomorphism of its space and put $\Theta(b)=\operatorname{tr}(\pi(b)A)$. Assume $\Theta$ kills `twistedDifferences μ θ`. Take any distribution $Q$ on $Y$ such that $\Theta(P(v,b))=Q(\widehat\varphi)$ for every pair of tests corresponding under $f$ in the sense of `Tempered.InChart`, using the Fourier transform for $\psi,\beta$ and the chosen Haar measure on $Y$.

If $p\in F^\times$ satisfies $p^h\to0$ and $a_n\in F^\times$ tends to zero, the distributions `dilateDistribution (a n) Q` satisfy `Tempered.ConicVanishing` for $p$ and $\{y:\chi(0,y)=\chi(0,0)\}$. Thus, for each compact set $C$ off this fiber and compact open additive subgroup $N\subseteq Y$, the distributions eventually vanish on all coset tests $1_{x+N}$ for which $p^h(x+N)\subseteq C$ for some $h\ge0$.

The result comes from thickening those frequencies in the moving space, using the normalized push to realize the corresponding test, and detecting nontrivial translations by `TwistedTranslationStatement`. The trace vanishes because the entire integrated operator vanishes.
