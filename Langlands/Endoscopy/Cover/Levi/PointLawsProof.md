# Exactness and the relative lift for the Levi cover

`Langlands.Endoscopy.Cover.leviPointLaws` proves `LeviPointLawsStatement`.
The pullback and the relative lift occur in T. Kaletha, *On L-embeddings
and double covers of tori over local fields*, Amer. J. Math. 148 (2026),
Definition 6.4.1(1) and Lemma 6.4.2, p. 1283. The cartesian argument extends
Definition 5.1.1 and Fact 5.1.2(1), p. 1258, to the possibly noncommutative
Levi cover. The source is `kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

## The extension on rational points

Write $q$ and $j$ also for the maps on rational points. They are continuous
by `continuous_affinePointsTarget`, since regular functions pull back to
regular functions. Affineness makes the three point spaces Hausdorff for
the evaluation topology and gives continuous group operations on $M(F)$.
Smoothness of $M$ gives local finite type, so `affinePointsLocallyCompactSpace`
applies over the locally compact Hausdorff field $F$.

Let $p_D$ and $i_D$ denote the projection and sign inclusion of the given
torus cover. The helper `extensionOfRow` takes the underlying group extension
of its topological short exact sequence, preserving both maps. Pulling this
extension back along $q$ gives the subgroup

$$ L=\{(z,m)\in D.\mathrm{DoubleCover}\times M(F)\mid p_D(z)=q(m)\}. $$

It inherits a Hausdorff group topology. Since $\mu_2(\mathbb C)$ is compact,
`pullback_ses` gives local compactness of $L$ and topological exactness with
inclusion $a\mapsto(i_D(a),1)$ and projection $(z,m)\mapsto m$. The kernel
is the finite image of the inclusion, hence discrete. The quotient map with
this discrete kernel is therefore a covering map. The torus cover is abelian,
so `pullbackExtension_central` gives centrality of the sign in $L$. The first
projection is continuous by restriction. The splitting on $\ker q$ sends
$m$ to $(1,m)$ and is continuous in both coordinates.

## The cartesian comparison

For the application to Lemma 6.4.2, $q$ is abelianization and the source
cover $C$ uses the complementary roots. The theorem takes a continuous
sign-preserving lift $g$ of $qj$ as input. For any such lift, the identity
$p_D g=qj p_C$ puts

$$ l(x)=(g(x),j(p_C(x))) $$

in $L$. Both coordinates are continuous. On $i_C(a)$ they give $i_D(a)$ and
$1$, so $l$ preserves the signs and lies over $j$.

The helper `liftComparison` applies `cartesian_of_over` to these two
extensions with the same compact kernel. It gives a topological group
isomorphism to $L\times_{M(F)}S(F)$ sending $x$ to $(l(x),p_C(x))$.
These coordinates determine the isomorphism uniquely. If $j$ is injective
and $l(x)=l(y)$, projecting to $M(F)$ gives $j(p_C(x))=j(p_C(y))$, hence
$p_C(x)=p_C(y)$. The two images under the isomorphism coincide, so $x=y$.
