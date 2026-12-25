# Separation by positivity on finite character spans

`Langlands.Endoscopy.CoTempered.starSpectral` proves
[`StarSpectralStatement`](StarSpectral.md) with the same universe
parameters `u v w i g r o a`. It uses only the two hypotheses of that
statement: the tempered input `L.TemperedInput G` and the spectral
comparison `StarSpectral.InRange (L.transfer K) G.degree`. The comparison
is used as given; this file does not derive it. The argument is finite
linear algebra on the spans `StarSpectral.space` of the character rows.

## ECR1 and injective labels at one key

The private lemma `StarSpectral.atKey` takes a tempered key `x` at `K`
with `x.G.degree ≤ G.degree`. `L.TemperedInput G` gives
`L.Character x.G x.ψ` and `TemperedSubset` at `x` for the table
`L.table K`. The second component of `Character` is ECR1 for the packet at
`x` and the principal datum `(L.transfer K).L x`, that is
`(L.transfer K).ECR1 x`. Bijectivity of the map to the support in
`TemperedSubset` makes the label map of the packet at `x` injective.

## The two finite sums

The private lemma `StarSpectral.row_sum` assumes ECR1 at a key `x` and
`Generic.TemperedBlocks (B.P x)`, that is, Arthur dimension one for every
block. In `StarSpectral.space D x` it proves

`∑ j, vec D x (some j) = [G : G°] • vec D x none`,

where `j` runs over the occurrences of the packet at `x` and
`[G : G°]` is `ECR.Kind.index` of the kind of the group: `2` for the
even orthogonal family and `1` otherwise. The identity is checked at each
principal matching pair `p`. ECR1 states that the twisted character of the
first member of `p` equals `connectedValue` of the packet at the second
member. By definition `connectedValue` is `Spectrum.distribution` at
`s = 0`: the inverse of the index times the sum over `j` of the pairing at
the class of `0 + sArthur` times the packet character. `Generic.TemperedBlocks.sArthur_eq_zero`
gives `sArthur = 0`, so every pairing value is a character at zero, equal
to one. Multiplying by the nonzero index gives the identity.

For a key presented by the table, `PacketTable.Presents` makes
temperedness of the parameter equivalent to `TemperedBlocks`. The
presentations `LocalSystem.presents` therefore supply this hypothesis at
every tempered key.

## No common label at two compared keys

The private lemma `StarSpectral.disjoint` assumes `Comparison D x y`, ECR1
and tempered blocks at both keys. Let `F` be the sesquilinear form of the
comparison and apply it to the two sums of `row_sum`. Since `F` is
conjugate linear in the first variable and linear in the second, the value
is a multiple of `F` on the two twisted rows, hence zero. Expanding by
additivity instead, its real part is the double sum over `i` and `l` of the
real parts of `F (vec D x (some i)) (vec D y (some l))`. Every
term is nonnegative. If the group and class of `j` at `x` equal those of
`k` at `y`, the term at `(j, k)` is positive, so the real part is positive,
a contradiction.

## The main theorem

Let `B` be the table `(StarBounded.cut G.degree L).table K`. Its
parameters are those of `L.table K`. Its occurrences at a key `x` are the
occurrences of `L.table K` together with a proof of
`x.G.degree ≤ G.degree`, with the same labels.

Take `σ : TableOcc B`, a tempered key `y` and an occurrence `j` of `B` at
`y` with `σ.code` equal to the group of `y` and the label of `j`. The first
components give equal groups. `PacketTable.group_eq` recovers the index of
a key from its group, so `σ.key.G = y.G`. Suppose `σ.key ≠ y`. Then
`InRange` applies to the ordered pair `(σ.key, y)`. The groups agree, the
degree bound comes from the occurrence of `σ`, both keys are tempered and
`σ.key` has good parity by `TableOcc.good`. ECR1 holds at both keys by
`atKey`; at `y` the degree bound comes from `j`. Tempered blocks hold by
the presentations. Now `disjoint` contradicts the common label, so
`σ.key = y`.

The second conclusion follows: `(B.P y).bad = (B.P σ.key).bad = 0`.

For injectivity of `TableOcc.code`, let two occurrences have the same
code. By the above their keys agree. The second components of the codes
are then labels in the same packet. Label injectivity from `atKey`
identifies the underlying occurrences of `L.table K`, and subtype
extensionality forgets the degree bound. Temperedness and good parity are
propositions, so the two occurrences are equal.

The main theorem raises the heartbeat limit to `1200000`. Its axioms are
`propext`, `Classical.choice` and `Quot.sound`.
