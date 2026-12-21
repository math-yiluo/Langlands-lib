# The untwisted identity on normalized sections

The theorem `identity` proves [IdentityStatement](IdentityStatement.md)
at universes `u, v`. For a stabilizing permutation of the inducing
blocks, the normalized map $R$ followed by induction of the block
identifications $e$ satisfies
$$
I_P(e)\circ R=1.
$$
This is the untwisted identity of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, Theorem 3.5.1, p. 78
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The formal statement treats two uses over a $p$-adic field. It gives
the L-normalized identity for tempered blocks with shifts fixed by the
permutation and equal across each inversion, and the Arthur-normalized
identity for the row images of centered discrete-series strings.
In the latter case the Whittaker normalization is imposed on the row
standard modules before descent.

## The two factors on sections

`blockRealization` applies to every `BlockIdentity`, so it gives the
same comparison with the standard parabolic model in both cases.

Let $R$ be the unique normalized map with the specified target. Its
normalization supplies the identifications of the permuted shape, blocks
and parameters with the target data. Conjugation by the Tits representative
acts on the product Levi by $m\mapsto (m_{\sigma^{-1}i})_i$, followed by
transport along the shape equality. This gives `blockLift`, using
`weylRepresentative_conj_leviEmbedding` for the matrix equality.

The tensor reindexing followed by transport gives an equivalence $d$ from
the Weyl translate of the inducing representation to the named target.
To check equivariance at a Levi element, write it as the image under the
lift of $m$, cancel the inverse action and apply `leviTensor_reindex`.
Transport commutes with both the embedding and the tensor action by
equality elimination. Tensoring the block equivalences after twisting
gives a second equivalence $b$ back to the source.

Write $E=I_P(d)$. Take the normalized factor $N=E^{-1} R$ and the
extension $T=b d$. For a tensor $y$, a source section $f$ and a group
element $g$, the two equations in `InBlockCoordinates` are
$$
T(y)=b(d(y)),\qquad d((Nf)(g))=(Rf)(g).
$$
The second equation follows from $E E^{-1}=1$ and uniqueness of $R$.
Conversely, for any operator with these formulas, the identity on source
sections and $E$ on target sections witness `Compares`. Both equalities are checked at
each group element by `induced_ext`. Thus `Compares.selfMap` gives the
identity of intertwining maps, including for nonadjacent repeated blocks.

## Independence of the normalized identification

The normalization on the standard modules also determines the operator
for other choices of block equivalences with compatible descents.
`LeviNormalized.tensor_eq` uses the untwisted version of the argument in
`TwistedGL.LeviTensorNormalizationProof`. Restrict a Levi Whittaker form to
one slot of a pure tensor and act by an upper unipotent element supported
in that slot. This gives a Whittaker form for that block. When each such
space is one-dimensional, `multilinear_eq_mul_of_slot_comparisons` makes
any two nonzero Levi forms proportional. When each block has scalar
endomorphisms, two families of equivalences differ by block scalars.
Their tensor maps differ by the product of those scalars. Both maps
after reindexing preserve the same nonzero form by proportionality, so
the product is one.

`BlockIdentity.of_standard` applies this argument to row standards with
tempered data and weakly decreasing real exponents. The scalar endomorphism
and Whittaker assertions follow from `standardEndomorphism` and
`temperedInductionWhittaker` by transport along `yEquiv`. For the same
source and target row images, let the first family be induced from the
weight spaces as in `StringIdentity`, and the second be any
Whittaker-normalized family on the row standards that descends through
the given quotient maps. Lift each factor of a pure tensor using
`blockImageQuot_surjective`. The two descent equations and equality of
the tensor maps on standards give equality on the quotient tensor.
Evaluation on sections gives equality of the induced maps, carrying
the first block identity over to the second. This argument requires
no Whittaker functional on the quotient.

`StringIdentity.standard_descent` makes this explicit for centered strings.
The hypothesis on the supplied maps concerns only their normalization
on the standards and compatibility with the quotient maps. The
weight-space identifications need only exist. `stringProjection` gives
temperedness and the required order. `StringIdentity` supplies the
auxiliary normalized maps, their descent and the block identity for that
descent. Both presentations of the permuted rows are transports of the
same original family, so they agree. `BlockIdentity.of_standard` now
applies to the supplied maps.

## Assembly

For adjacent blocks $i,j$, `twoBlockCoefficient` gives the equation
$$
\gamma(s_i-s_j)\,\Omega'_{ws}(Jf)=\Omega_s(f)
$$
in a right half-plane, writing the two Jacquet evaluations in their
respective section models. Here $J$ uses the signed transposition and
the chosen self-dual measure. By `jacquetSliceStatement`, equality on
all pair slices implies equality of the full Jacquet evaluations.
Applying this to the slices of the source and the scalar multiple of
the target integral transfers the coefficient law to an adjacent pair
inside any list. With `jacquetExistence` supplying the required families,
`JacquetSliceStatement.chamberCoefficient` extends the law by induction
on the number of inversions. Each length-additive step multiplies the
factors on two disjoint sets of inversions.

`identity_of_chamber` applies `equalExponentReduction` to this comparison,
`jacquetExistence` and `equalInversionShift`. At zero the self-map is a
scalar and fixes a nonzero Jacquet functional, so the scalar is one.
The shift comparison transports this identity by compact restriction.
For rows, `coTemperedRows` uses the equal-exponent result after sorting
the tempered blocks and descends along the surjective projection to the
row images. `stringIdentity` supplies the normalized identifications for
common shifts and centered strings. Together with `blockRealization` these
give all conjuncts of `IdentityStatement`. The final theorem `identity`
uses the chamber law proved above and has no extra hypotheses.
