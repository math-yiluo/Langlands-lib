# Root elements and the Iwasawa decomposition of a chart at the origin

This module states, for a chart whose root vectors are produced from its pinning by Weyl words, the existence of root elements over the separable closure $\Omega$ of the local field, together with an Iwasawa decomposition of the geometric points with respect to the stabilizer of the Lie bounds at the origin. The module states the proposition `OriginIwasawaStatement` and does not prove it.

## Weights in chart coordinates

`Chart.HasWeight C wt X` says that the Lie element $X$ lies in the weight space of the character `wt` of the chart torus, read in the chart coordinates `C.expand`. If $\mathrm{wt}\neq0$ the toral coordinates of $X$ vanish. For every root $b$ of the chart whose root differs from $\mathrm{wt}$, the coordinate of $X$ on $b$ vanishes. For $\mathrm{wt}=0$ this is the toral part, and for a root $\mathrm{wt}=b$ it is the line of the chart root vector of $b$.

## Root elements

A term of `Chart.RootElements C` consists of homomorphisms $s\mapsto x_a(s)$ from the additive group of $\Omega$ to the geometric points of the group, one for each root $a$ of the chart, together with endomorphisms $D_{a,n}$ of the geometric Lie algebra and a degree bound $N$, such that

$$
 \operatorname{Ad}(x_a(s))X=\sum_{n=0}^{N}s^nD_{a,n}X ,
$$

where $D_{a,n}=0$ for every $n>N$ (field `coeff_eq_zero`), $D_{a,0}$ is the identity and $D_{a,1}=\operatorname{ad}(X_a)$ is the bracket with the chart root vector $X_a$ (`Chart.root`). The family $(D_{a,n})_{n\ge0}$ is thus the full list of coefficients of the adjoint action of $x_a(s)$ as a polynomial in $s$. Since $\Omega$ is infinite these coefficients are determined by the adjoint action, so $D_{a,1}=\operatorname{ad}(X_a)$ is the actual linear term. In particular $N\ge1$ whenever $\operatorname{ad}(X_a)\neq0$. Each $D_{a,n}$ maps a vector of weight $\mathrm{wt}$ to a vector of weight $\mathrm{wt}+na$. It also maps vectors whose chart coordinates all have nonnegative valuation, that is vectors satisfying `Chart.splitBound C 0 0`, to vectors with the same property.

The fields constrain only the adjoint action of $x_a(s)$. They do not say that $x_a(s)$ lies in the root subgroup of $a$. For example, multiplying $x_a(s)$ by $\chi(s)$, where $\chi$ is a homomorphism from the additive group of $\Omega$ to the points of the centre, gives another term of `Chart.RootElements C` with the same coefficients.

The intended terms are the root elements of a Chevalley group. For a Chevalley basis element $X_a$ one has $x_a(s)=\exp(sX_a)$ and $D_{a,n}=(\operatorname{ad}X_a)^n/n!$. By Kostant's theorem the divided powers $(\operatorname{ad}X_a)^n/n!$ preserve the $\mathbb Z$-span of a Chevalley basis (Steinberg, *Lectures on Chevalley Groups*, §2, Theorem 2 and its corollaries). Hence they are defined in every characteristic and preserve the integral lattice. A chart produced from its pinning by Weyl words has root vectors that are, up to sign, Weyl conjugates of Chevalley basis elements, transported by the chart conjugator. Its lattice of integral chart coordinates is the corresponding transport of the Chevalley lattice.

## The Iwasawa decomposition

`Chart.RootElements.Iwasawa e` asserts the following. Let $\theta$ be a $\mathbb Z$-linear form on the character lattice that vanishes on no root, and let $l$ be a list without repetition of exactly the roots $a$ with $\theta(a)>0$. Then every geometric point $g$ factors as

$$
 g=t\cdot\prod_{a\in l}x_a(s_a)\cdot c ,
$$

with $t$ a point of the chart torus (`Chart.point`), elements $s_a\in\Omega$, the product taken in the order of $l$, and $c$ in `Chart.splitStabilizer C 0`, the subgroup preserving every Lie bound of `Chart.splitBound` at the origin.

The roots with $\theta>0$ form a positive system. For the Chevalley root elements described above, the products of their root elements in any fixed order exhaust the unipotent radical $U_\theta$ of the corresponding Borel subgroup (Steinberg, *Lectures*, §3, Lemma 17). For these witnesses the factorization is the Iwasawa decomposition $G=BK$ for the Borel subgroup $B=TU_\theta$. For an arbitrary term of `Chart.RootElements C`, such as a central twist of the Chevalley root elements, the ordered product need not lie in $U_\theta$, and `Chart.RootElements.Iwasawa` asserts only the displayed factorization. Here $K$ is the group of points with integral matrix coordinates in the Chevalley lattice, contained in the stabilizer of the integral Lie lattice. Steinberg proves $G=BK$ in *Lectures*, §8, Theorem 18 (printed p. 68). The proof combines the Bruhat decomposition with the inclusion $\varphi_\alpha\mathrm{SL}_2(\theta)\subseteq K$ of the rank-one groups (Lemmas 48 and 49). The remark after Lemma 48 notes that its proof works for every integral domain $\theta$ that is the intersection of its localizations at maximal ideals. The valuation ring of $\Omega$ is local, so this condition holds although its valuation is not discrete. An element of $\Omega$ with a power that is a unit of the valuation ring is itself a unit, which is the step of Lemma 49(c) that uses unique factorization. For a field with a discrete valuation the decomposition is also Iwahori–Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings of $\mathfrak p$-adic Chevalley groups*, Publ. Math. IHÉS 25 (1965), Proposition 2.33 (printed p. 42), proved via the case of $\mathrm{SL}_2$ (Proposition 2.3).

## The statement

`OriginIwasawaStatement` asserts that every chart satisfying `Chart.FromWords` for some family of Weyl words has root elements for which `Chart.RootElements.Iwasawa` holds. Both $\theta$ and the order of the product are arbitrary. A user can therefore put the roots of a Levi subgroup first and order the remaining positive roots by a cocharacter degree.
