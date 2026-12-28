# Proof of the regular elliptic obstruction and κ-inversion

This module proves [`GlobalObstructionStatement`](GlobalObstruction.md). This is the regular elliptic case of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), Theorem 6.6, pp. 381–384, together with the character average (9.6.4), p. 395. The main step is the implication

`globalObstruction_of_variations : FirstObstructionStatement → TorusVariationStatement → OrbitVariationStatement → GlobalObstructionStatement`.

Its three hypotheses are the statements of [`FirstObstruction`](FirstObstruction.md), [`TorusVariation`](TorusVariation.md) and [`OrbitVariation`](OrbitVariation.md). The argument also uses `kottwitzGroup_exact` for [finiteness of $\mathfrak K(T_0/F)$](KottwitzGroup.md) and [`rationalImage`](RationalImage.md) for the image of localization.

## Notation

Fix a `RegularDatum` $r$ satisfying `IsRegularElliptic`. Let $T_1$ be the preimage torus `r.a.scTorus`, let $\mathfrak K=\mathfrak K(T_0/F)$ be `kottwitzGroup r.a`, and let $a$ be an adelic class in the fibre of the geometric class $[\psi(\gamma_0)]$. The global Tate–Nakayama hypothesis, applied to $T_1$ (a torus by `scPreimage_isTorus`), gives an isomorphism
$$e : H^1(F,T_1(\bar{\mathbb A})/T_1(\bar F)) \xrightarrow{\sim} \operatorname{Hom}(\pi_0(\hat T_1^{\Gamma}),\mathbb C^\times)$$
characterized by $e(y)(\pi_0(\kappa))=v \iff$ `HasAdelicTorusValue y κ v`.

## The restricted character

`kottwitzCharacter a e` is the homomorphism $y\mapsto \chi_y$, where $\chi_y(\kappa)=e(y)(\pi_0(\kappa))$ for $\kappa\in\mathfrak K\subseteq\hat T_1^\Gamma$. The construction uses `MonoidHom.compHom'` to preserve multiplicativity in $y$. The characterization of $e$ gives three properties.

- `hasAdelicTorusValue_kottwitzCharacter` gives `HasAdelicTorusValue y κ (χ_y κ)` for every $\kappa\in\mathfrak K$.
- `kottwitzCharacter_eq_of_hasAdelicTorusValue` identifies any value $v$ satisfying `HasAdelicTorusValue y κ v` with $\chi_y(\kappa)$.
- `forall_hasAdelicTorusValue_one_iff` says that $y$ has value $1$ at every $\kappa\in\mathfrak K$ exactly when $\chi_y=1$.

Combining the last item with `TorusVariationStatement` gives `RegularDatum.isTorusVariation_iff`. A class is a torus variation exactly when $\chi_y=1$. The hypotheses `IsConnectedReductive G₀` (from quasi-splitness), `IsSimplyConnected r.a.derived` and `IsEllipticTorus r.a` come from `IsRegularElliptic`.

## Independence of the representative

Let $\gamma,\gamma'$ be two representatives of $a$ with first classes $y,y'$. They exist by `FirstObstructionStatement`, because a representative of $a$ lies in the geometric class (`RegularDatum.fromAdeles_mk_eq`). Write $\gamma'=c\gamma c^{-1}$. By `OrbitVariationStatement`, $y'/y$ is a torus variation, so $\chi_{y'/y}=\chi_{y'}/\chi_y=1$. This is `RegularDatum.kottwitzCharacter_firstClass_eq`.

## Existence and uniqueness

Choose a representative $\gamma$ of $a$ with first class $y$.

- `RegularDatum.hasObstruction_kottwitzCharacter` proves that $\chi_y$ satisfies `HasObstruction a`. For every representative $\gamma'$, take its first class $y'$. Then $\chi_{y'}=\chi_y$ by the previous section, and `HasAdelicTorusValue y' κ (χ_y κ)` holds.
- `RegularDatum.eq_kottwitzCharacter_of_hasObstruction` proves uniqueness. Apply `HasObstruction a χ` to $\gamma$. This gives a first class of $\gamma$, which equals $y$ by uniqueness in `FirstObstructionStatement`. Its values are $\chi(\kappa)$, so $\chi=\chi_y$ by the characterization of $e$.

## Triviality of the character

`RegularDatum.kottwitzCharacter_eq_one_iff` proves that $\chi_y=1$ exactly when $a$ contains a rational section.

- If $\chi_y=1$, then $\chi_{1/y}=1$. So $1/y$ is a torus variation, and `OrbitVariationStatement` gives $k$ such that $k\gamma k^{-1}$ has first class $1$. By `FirstObstructionStatement`, $k\gamma k^{-1}$ meets $G(F)$ under conjugation by the image $u$ of some $g\in D(\mathbb A_F)$. Then $(uk)\gamma(uk)^{-1}$ is a rational section in $a$ (`RegularDatum.meetsRational_of_meetsByDerived`).
- If $x_{\mathbb A}\in a$ for a rational section $x$, the trivial conjugator shows that $x_{\mathbb A}$ meets $G(F)$ (`RegularDatum.meetsByDerived_extendSection`). Hence its first class is $1$, and $\chi_y=\chi_1=1$ by independence of the representative.

`RegularDatum.mem_range_localize_iff` restates `rationalImage` for $G$. It identifies membership of $a$ in the image of `localize` with the existence of a rational section in $a$. The instances `IsAffineHom` and `LocallyOfFiniteType` of the structure morphism come from `IsConnectedReductive G`. This gives the second equivalence of the statement.

## The average

`character_average` proves the orthogonality relation for a character $\chi$ of a finite group $K$.
$$|K|^{-1}\sum_{k\in K}\chi(k)=\begin{cases}1&\chi=1,\\0&\chi\neq1.\end{cases}$$
For $\chi\ne1$, pick $b$ with $\chi(b)\ne1$. Reindexing the sum $S$ by $k\mapsto bk$ shows $\chi(b)S=S$, so $S=0$. Applied to $\mathfrak K$ (finite by `kottwitzGroup_exact`) and combined with the localization criterion, it gives
$$\frac1{|\mathfrak K|}\sum_{\kappa\in\mathfrak K}\chi(\kappa)=\mathbf 1_{\operatorname{im}(\mathrm{localize})}(a).$$

## Discharging the hypotheses

The theorem `globalObstruction` applies `globalObstruction_of_variations` to
[`firstObstruction`](FirstObstructionProof.md), [`torusVariation`](TorusVariationProof.md)
and [`orbitVariation`](OrbitVariationProof.md). This proves `GlobalObstructionStatement`
with the global Tate–Nakayama hypothesis retained exactly as in the statement.
