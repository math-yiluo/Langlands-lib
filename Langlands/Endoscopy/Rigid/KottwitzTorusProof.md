# The Kottwitz isomorphism for tori

`kottwitzTorus` proves `KottwitzTorusStatement`. Let \(F\) be a nonarchimedean
local field of characteristic zero, \(K\) a separable closure and
\(\Gamma=\operatorname{Gal}(K/F)\). Fix a distinguished extension
\(\mathcal E\) by the pro-torus. The proof constructs maps on geometric
cocharacters, proves that their fibres are the cosets of the augmentation
submodule, and shows that every basic class occurs. Thus they give bijections
\(X_*(S)_\Gamma\simeq B(S)\). Naturality and the Newton condition alone
determine the family.

## Construction at a splitting level

For each open normal subgroup \(N\), restriction identifies
\(\Gamma/N\) with the Galois group of \(K^N/F\), so its index is the
field degree. Distinguishedness and the embedding of the kernel give a
fundamental coordinate by `FundamentalCoordinate.exists_of_distinguished`.
Fix one such coordinate per level. For any torus \(S\) split at \(N\),
apply `KottwitzTransport.representative` to a cocharacter \(y\). This
cocycle restricts on the kernel to
\[
    x\longmapsto (N_{K^N/F} y)(x_N).
\]
The construction commutes with morphisms of tori split at the same level.
The continuous section in distinguishedness allows the lifting theorem
`KottwitzTransport.surj` to be used at each level.

## Comparison and uniqueness

Suppose the lattice of a torus is regular for \(\Gamma/N\). Any basic
cocycle with the displayed restriction has the class of a representative
at \(N\), for some cocharacter \(v\), by lifting. Cohomologous cocycles
agree on the kernel. The equality of evaluations there implies equality
of norms by `dPoints_eval_ext`. The difference \(y-v\) therefore has
norm zero and belongs to the augmentation submodule by
`mem_augmentationImage_of_regular`. The class criterion in
`KottwitzTransport.eq_iff` identifies the two classes.

For an arbitrary torus, `regularTorusLift` expresses \(y\) as the image of
a basis element of such a regular lattice under a morphism of tori. At a
finer splitting level the kernel evaluation is unchanged by
`SplitsAt.eval_refine`. The preceding argument identifies the two classes
on the regular torus, and applying the morphism identifies their images.
Two levels can be compared at their intersection. This proves that choosing
one splitting level for each torus defines a family whose value is given by
the construction at every splitting level.

At a common level for two tori, functoriality of the representatives and
`mapBasicTorus_eq_of_eq` give naturality for arbitrary representatives.
`basic_restrict_eq` gives the Newton formula for all representatives as well.
Conversely, for any family satisfying these two conditions, its Newton
formula identifies its class on the regular torus with the constructed one.
Naturality along the lifting morphism then gives equality on every torus.

## Bijection on coinvariants

The class criterion at a single splitting level yields precisely the
claimed equivalence for equality of images. For surjectivity, choose a
representative of a basic class. Its restriction is evaluation of some
cocharacter at a level which need not split the torus. Intersect this level
with a splitting level and multiply the cocharacter by the relative index.
The transition law of the pro-torus identifies the two evaluations, so the
lifting result at the intersection supplies a preimage.
