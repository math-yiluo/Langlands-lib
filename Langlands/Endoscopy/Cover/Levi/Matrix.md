# Factoring the two torus embeddings in a matrix realization

`LeviMatrixStatement` is a conditional form of Kaletha, *On L-embeddings
and double covers of tori over local fields*, Amer. J. Math. **148** (2026),
Proposition 6.3.1 and Lemma 6.4.3. It uses (4.1.1), p. 1252, the comparison
of Proposition 5.4.6 and §5.5, pp. 1267–1268 and 1274, and (6.2.1),
Corollary 6.2.2 and Fact 6.4.4, pp. 1280–1284
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
The statement uses the Weil form and the Library's `IsChiEmbedding` for
the Langlands–Shelstad matrix part. It includes existence and allows
independent choices of the two classical representatives.

## Pinned inputs

Let $S\xrightarrow{j}M\xrightarrow{m}G$ be maps over a characteristic-zero
locally compact nontrivially normed field $F$. Both groups are connected
reductive, with affineness and local finite type explicit. Assume $j$ and
$m\circ j$ exhibit $S$ as a maximal torus, split over a finite Galois
normed extension $K/F$. Thus `A` and `D` are the two `CoverDatum.ofRoots`
for $R(S,M)$ and $R(S,G)$. Use reduced split pairings for those inclusions,
bases, corresponding gauges `p,d` and Tits systems `U,V`. Write $u,v$ for
the resulting cocycles. The continuous projection $q$ from a topological
group $W$ onto $\operatorname{Gal}(K/F)$ is surjective.

The matrix L-groups `L,H` have pinned realizations with sections `σ,σG`.
The torus embeddings in matrices agree on analytic dual points with
$i:\widehat S\to\widehat M$ and $h i:\widehat S\to\widehat G$. The
extensions `X,O` have the indicated inclusions over $1$ and projections
to $W$, with topological exactness for `O` and for `X` via `Y`. The
ordinary dual extension `Y` has splitting `σ` with its Weil coordinate.
For a cover datum `Q` on `T`, gauge `c` and Tits system `C`, transport
its cocycle by the dual of the intertwiner `f` to obtain $t$. This uses
`Y.center` to include the dual of the coefficient module in $\widehat M$.

The geometric application uses a twisted Levi, $T=M_{\rm ab}$, the
Weyl-orbit datum on $T$ and the map from the algebraic fundamental group
to the cocharacters of $T$. The statement isolates the calculation
once the pinned identities are available. It does not deduce them from
an arbitrary $m$, identify `T` with the abelianization or impose a
geometric origin on `Q` or `f`. In particular `IsLeviSection` supplies
the injection $h$, projection, twisted action and central factor of the
section $n:W\to{}^LG$. The two prescribed pinned lifts are

$$
k(w),\qquad h(k(w))\,n(w)_1\,\sigma_G(w)^{-1},
$$

where the subscript denotes the matrix part. The second hypothesis uses
the aligned Tits product from the proof on p. 1282 directly. Deriving
that product geometrically requires the compatible choices in that argument.

## The covered triangle

There exist canonical torus embeddings `uM,vG` into the two ordinary
matrix L-groups for $u,v$ respectively. There are also embeddings `emb`
from the covered Levi and $\alpha$ into it from the **full** torus twist
$v$. On $(z,w)$ the underlying point of $\alpha$ is
$X.\mathrm{inl}(i(z) k(w))\,Y.\mathrm{splitting}(w)$, the same as `uM`
in the coordinates for $u$. The composite with `emb` is exactly `vG`.
These conclusions precede the choice of reciprocity and χ-data.

For the deduction, apply `canonicalEmbedding` to the two actual maximal
tori. Uniqueness in `pinnedTitsProduct` identifies the representatives
in the canonical maps with the two displayed lifts. At the identity the
internal formula gives $k(1)=1$. Multiplying the second lift by
$\sigma_G(w)$ recovers $h(k(w))n(w)_1$. These are the coordinates
required by `LeviEmbeddingStatement` and `LeviFactorizationStatement`.

## The ordinary triangle

Take a common reciprocity family for `A,D,Q` in the sense of
`IsArtinFamily`, continuous χ-data $\beta$ for `Q` and Weil choice `B`.
Write $r(w)$ for its cochain mapped through `analyticPull f` and
`Y.center`. There is a continuous group isomorphism $\tau$ from the
ordinary to the covered Levi, multiplying the underlying point over $w$
on the left by $r(w)$. The composite on a point with coordinates $(d,w)$
is $O.\mathrm{inl}(h(d\,r(w)))n(w)$. This is the formula of
`LeviWeilTwistStatement` followed by the covered embedding, using centrality.

Now take a signed, equivariant, label-preserving partition of `D` into
`A` and `D'`, with the stated gauge restrictions. Let $\chi$ on the
character lattice restrict to continuous χ-data for `D`. The extra
input for this $\chi$ is one Weil choice on `D'` such that its cochain
$b(w)$ for $\chi$ on the complementary labels satisfies

$$
r(w)=i\big(z_0\,b(w)\,q(w)(z_0^{-1})\big)
$$

for one $z_0\in\widehat S$ and every $w$. This is the comparison used
in Proposition 6.3.1 after inflation. The statement takes this relation
as a hypothesis and does not assert a converse about inflation.

Classical matrix parts exist on both sides. For **every** such pair,
there are injective continuous homomorphisms $\xi,\xi'$ from the ordinary
torus Weil form with those matrices in `HasWeilMatrix`. For a single
$z\in\widehat S$ depending on the pair, on the whole source one has

$$
\mathrm{emb}\circ\tau\circ\xi =
\operatorname{Ad}(h(i(z)))\circ\xi'.
$$

Indeed, restriction in `LeviPartitionStatement` and `admissibleRoots`
give both Langlands–Shelstad χ-data conditions. Use `chiDataComparison`
in each group. It gives existence and realizes arbitrary classical parts
as twists of the canonical maps by χ-parameter lifts. Join the internal
Weil choice with the supplied complementary choice. The product cochain
agrees with the independently chosen full cochain up to a single torus
boundary by `LeviPartitionStatement` and `chiParameter`. Multiplying by
the displayed boundary gives the cochain relation of `LeviClassicalStatement`,
which yields the asserted conjugation. The conjugator lies in the torus
because the pinned representatives are aligned. No ordinary torus
correspondence or conjecture on packets enters this deduction.
