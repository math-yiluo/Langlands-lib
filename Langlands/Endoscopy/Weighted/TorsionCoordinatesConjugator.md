# An unramified conjugator between maximal tori

This module proves the conjugacy step used for
[`TorsionCoordinatesStatement`](TorsionCoordinates.md). Let $F$ be a
nonarchimedean local field, $\bar F$ its separable closure and $k\subset\bar
F$ the maximal unramified extension (`inertiaFixedField F`).

## Points under base change

`affineBaseChangeEquiv_map` is a naturality statement for
`Lie.affineBaseChangeEquiv`. This equivalence identifies $A$-points of a
group scheme base-changed from $k$ to $K$ with $A$-points of the original
group. The lemma says it carries composition with the pullback of a scheme
map $f$ to composition with $f$. It is proved componentwise with
`Over.pullback_map_left` and `pullback.lift_fst`.

## The conjugator

`exists_conjugator` takes a connected reductive $F$-group $H$ and two maximal
tori $s\colon S\to H$, $u\colon U\to H$ that split over $k$. It returns a
point $y\in H(\bar F)$ that comes from $H(k)$ and satisfies

$$
 y\,s(S(\bar F))\,y^{-1}=u(U(\bar F)).
$$

This is the conjugacy of maximal split tori (Borel–Tits) over $k$. Waldspurger
uses it to move a torus into the reference torus by an unramified
conjugator (*Endoscopie tordue*, 2006 manuscript, §5.3(iv)).

The proof first extends scalars to $k$ and then computes on geometric points.

1. $H_k$ is connected reductive (`IsConnectedReductive.baseChange_fieldPoint`),
   and `maximalTorusBaseChange` makes $s_k$ and $u_k$ maximal tori. Since they
   are split, `IsMaximalTorus.isMaximalSplitTorus` makes them maximal split tori.
2. `maximalSplitTorusConjugacy` gives $g\in H(k)$ and an isomorphism
   $e\colon S_k\cong U_k$ with $u_k\circ e=\operatorname{int}(g)\circ s_k$.
3. Put $y$ for the image of $g$ under `affinePointMap` along
   $k\hookrightarrow\bar F$. `Lie.affineBaseChangeEquiv_constantPoint`
   identifies $y$ with the $\bar F$-point of $H$ given by the constant point
   of $H_k$.
4. For every $\bar F$-point $x$ of $S_k$, `affineBaseChangeEquiv_map` and
   `comp_innerIso_hom` give $y\,s(x)\,y^{-1}=u(e(x))$. Since $e$ is a
   bijection on points (its inverse is $e^{-1}$), the conjugate of the image
   of $S$ is the image of $U$.
