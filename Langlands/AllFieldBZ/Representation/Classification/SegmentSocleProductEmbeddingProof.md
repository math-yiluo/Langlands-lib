# Embedding in an actual product of segment socles: proof

The theorem `Langlands.AllFieldBZ.Classification.segmentSocleProductEmbedding`
proves `SegmentSocleProductEmbeddingStatement.{uF,uV}`. For every
nonarchimedean local field package `F` with topological data `T`, every rank
\(n\), including \(n=0\), and every irreducible smooth representation \(\pi\) of
\(\mathrm{GL}_n(F)\) in the stated universe, it constructs a
`SegmentProductDatum` of total degree \(n\). Every block of the datum is an
actual segment socle (`IsSegmentSocle`), and \(\pi\) is an irreducible
subrepresentation of the actual normalized induced representation
`SegmentProductDatum.induced`.

## Source

This is the first step of the proof of Theorem 6.1(c) in Zelevinsky (1980),
§6.7, printed p. 190. There, for an irreducible \(\omega\), the set
\(\mathcal O(\omega)\) of ordered sequences \((\Delta_1,\dots,\Delta_r)\) with
\(\omega \hookrightarrow \langle\Delta_1\rangle\times\cdots\times\langle\Delta_r\rangle\)
is non-empty "by 1.10". Proposition 1.10 (printed p. 174) embeds \(\omega\)
into a product \(\rho_{i_1}\times\cdots\times\rho_{i_r}\) of irreducible
cuspidal representations. §3.1 (printed p. 181) writes every cuspidal
\(\rho\) as \(\langle[\rho,\rho]\rangle\), and §6.5 (printed p. 189) takes the
identity representation of \(G_0=\{e\}\) for the empty multiset. The Lean
proof follows this route.

## Positive rank

`Langlands.AllFieldBZ.glSupercuspidalEmbedding` is the Library's all-field
form of Proposition 1.10. It gives cuspidal data \(\rho_1,\dots,\rho_k\),
supercuspidal representatives \(A_i\) of them, and an irreducible embedding of
\(\pi\) into `cuspidalProductInduced ρ h A`, the normalized product
\(A_1\times\cdots\times A_k\).

The private definition `ofCuspidals` builds a segment product datum. Its
\(i\)-th segment is the singleton `SegmentSingleton.singleton T ρᵢ`, and its
\(i\)-th block is \(A_i\) transported by `SegmentSingleton.castRank` along
`SegmentSingleton.singleton_degree`, which says that the degree of the singleton
is \(\operatorname{rank}\rho_i\). Each such block is an actual segment socle by
`SegmentSingleton.singleton_isSegmentSocle` (module
`SingletonSegmentSocle`).

The two normalized products differ only by these rank casts. The private
`normalizedProductRankCastIso` removes the pointwise equality of the two size
functions (`cases` on the function equality obtained by `funext`). After that
the isomorphism is the identity. `IsIrreducibleSubrepresentation.of_equiv`
then transports the embedding of \(\pi\) to the product of segment socles.

## Rank zero

Here the datum is the one with no segments. Its family of blocks is empty, so
every block is vacuously a segment socle.
`SegmentProductRankZero.zeroDatumLineEquiv` identifies its induced carrier
linearly with \(\mathbb C\). The group \(\mathrm{GL}_0(F)\) is a subsingleton
(`GeneralLinear.subsingleton_of_rank_eq_zero`).
`Langlands.Classification.isIrreducibleSocle_of_subsingleton_linearEquiv`
says that every irreducible representation of a trivial group is the
irreducible socle of a representation on a line. In particular \(\pi\) is an
irreducible subrepresentation of the empty product.

[Zelevinsky (1980)](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)
