# Symplectic factors for a representative of negative determinant

`Langlands.Endoscopy.Outer.oddFactors` proves
[OddFactorsStatement](OddFactorsStatement.md). Let $P=B.P\,x$ and write
$M_+,M_-$ for its two multisets before twisting. The proof uses the full
representative $s$ throughout.

## Parity of the two parts

`minus_dimension_cast` expands the dimension of the negative multiset as a
sum over good occurrences. In $\mathbf Z/2\mathbf Z$ this gives

$$
\dim M_- = \sum_{j\, :\, s_j\ne 0} \dim P_j
         = \sum_j s_j \dim P_j = \det(s).
$$

Indeed, a zero coordinate contributes zero, and every nonzero coordinate
is one. The filter runs over occurrences, so equal blocks still contribute
separately. Since $s$ lies outside the determinant kernel, $\dim M_-$ is
odd. By `Generic.split_blocks` the two multisets sum to all blocks of $P$,
including both halves of the bad part on the positive side. Their dimensions
therefore sum to `x.G.degree` by `B.degree`. The source is even orthogonal,
so this degree is even and $\dim M_+$ is odd as well.

## Ordered ranks

`even_source` also identifies the source extension tag as `none`. The two
keys belong to the same table and share that tag. For either side,
`Generic.factor_dimension` uses `B.twist_dim` to preserve the multiset
dimension. The side's `eq` and `B.degree` then identify it with the key's
standard degree. The tag excludes unitary indices, and both orthogonal
families have even standard degree. Hence `odd_index` leaves only `sp n`.
`odd_side` recovers the degree $2n+1$ and uses `B.kind` and `B.group_eq`
to identify the kind of the actual twisted parameter.

Applying this argument first to the positive side and then to the negative
side gives ranks $a,b$ with dimensions $2a+1,2b+1$, respectively. Their
sum is $2(a+b+1)$. Each summand is positive even at rank zero, so each
factor satisfies `Index.Smaller` relative to the source.

## Arthur elements and temperedness

The temperedness equivalence in `B.Presents x` gives Arthur dimension one
for every block of $P$. Each side is a submultiset of the partition, and
`Generic.factor_tempered` carries this property through each twist using
`B.twist_arthur`. Thus `Generic.TemperedBlocks.sArthur_eq_zero` applies
three times. In each case the sum over good occurrences of even Arthur
dimension is empty. For each factor key separately, the side equality
and the reverse implication in its presentation give temperedness when
that presentation holds.

The standard degrees, block decomposition, determinant, Arthur element and
ordered split follow the conventions of Atobe, Gan, Ichino, Kaletha,
Mínguez and Shin, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §§1.5–1.6, pp. 19–22,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The argument uses the degree and twist laws of a supplied packet table
and requires no endoscopic character identity.
