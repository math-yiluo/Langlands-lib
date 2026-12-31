# Localization of first cohomology over the geometric adeles

Let $T$ be a torus over a number field $F$. Put $B=\bar F\otimes_F\mathbb A_F$ and $\Gamma=\operatorname{Gal}(\bar F/F)$. In §2.3 of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), printed p. 376, the first step towards (2.3.1) identifies the adelic cohomology with a restricted sum of local cohomology sets. For a torus with trivial twisting cocycle this gives

$$
 H^1(\Gamma,T(B))\simeq\bigoplus_v H^1(F_v,T).
$$

Here the coefficients are points over the geometric adeles, before quotienting by the diagonal $T(\bar F)$. Complex places contribute the trivial group. The finite and real places use the same embeddings as [the Kottwitz group](KottwitzGroup.md).

## Restriction of a cocycle

`IsAdelicCocycle F T b` requires a locally constant map $b\colon\Gamma\to T(B)$ with $b_{\sigma\tau}=b_\sigma\,\sigma(b_\tau)$. The action on $B$ is on the first factor. For an extension $L/F$, `LocalPoints F L T` is $T(\bar L)$ with its $\Gamma_L$-action. `LocalTorusH1` uses locally constant cocycles with these discrete coefficients. `localPointMap` applies a homomorphism of commutative group schemes to these points.

Take $L=F_v$, the evaluation $p_v\colon\mathbb A_F\to F_v$ and the embedding $j_v\colon\bar F\to\bar F_v$ from `PlaceEmbeddings.standard`. Write $d_v\colon\Gamma_{F_v}\to\Gamma$ for the corresponding `finiteDecomposition` or `realDecomposition`. The algebra map `localProjection` sends $a\otimes x$ to $j_v(a)p_v(x)$ in $\bar F_v$. Write $P_v$ for `localPoint`, its induced map on points. `IsLocalComponent` requires a locally constant cocycle representing the given local class $c_v$ with values

$$
 z_v(\sigma)=P_v\bigl(b_{d_v(\sigma)}\bigr).
$$

`IsFiniteComponent` uses `adeleFiniteEvaluation` and `IsRealComponent` uses `adeleInfiniteEvaluation`.

## Three assertions

`AdelicTorusLocalizationStatement` expresses the following consequences of the direct sum description on representatives.

1. For every adelic cocycle $b$ there is a finite set $S$ of finite places such that every component of $b$ at a finite place outside $S$ is trivial.
2. If every finite and real component of $b$ is trivial, there is a $t\in T(B)$ with $b_\sigma=t\,\sigma(t)^{-1}$ for all $\sigma$. This is the coboundary of $t^{-1}$ in the convention of [torus variation](TorusVariation.md).
3. Given a finite set $S$ of finite places, local classes trivial at the finite places outside $S$, and arbitrary real classes, there is a single adelic cocycle realizing all these components.

The component conditions are relations on cocycles and classes. The statement does not package the localization map as an isomorphism or separately assert existence of the local restriction of every cocycle.

The local point type `LocalPoints` and its group and Galois action instances allow the ground field and extension to lie in any common universe. The first cohomology statement uses fields in `Type`.
