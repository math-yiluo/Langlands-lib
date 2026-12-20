# Matching the two summands of a maximal induction

`Langlands.Endoscopy.CoTempered.summandPair` proves `SummandPairStatement`.
The order of the two co-tempered ranges is fixed by the marked indices.
The order on the other side of the swap is determined by transporting
projections through the comparison of the whole inductions.

## The two ranges and the finite action

Fix an inducing class $c$ in residual support and choose an occurrence $d$
with this label. For an index $j$ over $c$, let $z_j$ be the value at the
single reflection `p.flipAll` of the character of `N.matchOcc ⟨d, j⟩`.
The one-block hypothesis, the separating sign pairing and `R.Realizes p N`
give $z_k=-z_j$ for distinct indices by `oppositeReflectionSigns`.
Given $b\ne b'$, a third index would have sign both $-z_b$ and
$-z_{b'}=z_b$. This contradicts $z_b\in\{1,-1\}$. The argument requires
no pair to exist over a class with only one constituent.

Write $i_j$ and $q_j$ for the inclusions and projections of `S c`.
Each model is irreducible, hence nonzero, and $q_j i_j=1$ makes its image
nonzero. Applying $q_b$ to an equality $i_b v=i_{b'}w$ gives $v=0$ by
orthogonality. The splitting identity now reads

$$
x=i_b q_b x+i_{b'}q_{b'} x.
$$

Thus `twoRanges` takes the actual images in this order as the complementary
subrepresentations. Pullback along $e$ preserves both subspaces and replaces
the action at $g$ by the action at $e(g)$. Under `PacketCoordinates.Normalized`,
`PacketTable.Transfers.Operators.multiplicativeAction` applies at each class
with the same finite group `p.Normalizer` and word map `p.word`. Together
with the given occurrence data, splitting and ordered indices this proves
`TemperedSplitting`. This part asserts no analytic temperedness criterion.

## Finding indices at the original parameter

For the last conclusion, multiplicity freedom makes the labels of `S c`
distinct. Indeed, `N.preserves` turns equal labels into equal ambient
labels of matched occurrences. Injectivity of the ambient label map and
then of `N.matchOcc` gives equality of the marked indices over $d$.

`InductionComparisons` gives an auxiliary splitting of the co-tempered
induction indexed by summands at the original parameter. Project $i_b$
to its constituents. At least one projection is nonzero by the total sum
identity. By `Representation.IsIrreducible.bijective_or_eq_zero`, such a
map is bijective, so the two models have the same irreducible class by
`SmoothRep.irreducibleIsoClass_eq_of_equiv`. Applying this also to $b'$
gives two distinct indices. For the ranges at the original parameter use
the splitting supplied by its realization and apply the preceding pullback
argument to those indices. Denote the resulting pair by $Q$, and the
ordered co-tempered pair by $P$.

## Transport and order of the projections

Projection onto either part along the other is equivariant because both
subspaces are invariant. Denote the two endomorphisms for $Q$ by $E_i$.
They are distinct idempotents and each differs from zero and the identity,
as seen on nonzero vectors of the two parts. For an endomorphism $f$ put

$$
F(f)=\iota\circ D(f|_H)\circ\iota^{-1}.
$$

Restriction preserves the underlying linear maps. Faithfulness of $D$ and
invertibility of $\iota$ therefore make $F$ injective. It preserves zero
by additivity, and preserves composition and identity by functoriality.
`FullEndomorphisms` gives full-group intertwiners $k_i$ with
$k_i|_H=F(E_i)$. They too are distinct idempotents different from zero
and the identity. This passage to the full group permits the use of
irreducibility before restriction.

For any such idempotent $k$, put $f=k i_b$. Every $q_j f$ for $j\ne b$
vanishes by distinctness of the labels. Thus $f=i_b q_b f$. If $f$ is
nonzero it is injective by irreducibility of its source, and

$$
f q_b f=k i_b q_b f=k f=f
$$

gives $q_b f=1$. Hence $k$ acts by zero or identity on the range of $i_b$,
and likewise on the other range. The two constant choices are excluded,
so $k$ is one of the two projections for $P$. As the two images are
distinct, they give these projections in one order or the other. In the
second case `swapTempered` reverses both the subspaces of $Q$ and the
indices witnessing `TemperedSplitting`.

## The inclusion identities

Both restricted parts on each side are smooth by `isSmooth_of_injective`.
Their projections give retractions, so stability under retracts puts the
parts in the full subcategory of the model. After ordering, let $a$ be a
dualized restricted inclusion followed by $\iota$, and let $b_0$ be its
retraction obtained using $\iota^{-1}$ and the dualized projection.
Write $c_0,d_0$ for the corresponding restricted inclusion and retraction
on the co-tempered side. The equality of the two idempotents says
$a b_0=c_0 d_0$. Since $b_0 a=1$ and $d_0 c_0=1$, the maps $d_0 a$ and
$b_0 c_0$ are inverse, with $c_0(d_0 a)=a$. This is the square required
by `AubertModel.Matched` for each inclusion. The ordinary or componentwise
operator comparison is retained from the hypotheses.

## Source and scope

The motivation is the decomposition immediately preceding Lemma 6.3.2
and the passage to the two Aubert dual summands in its proof in Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §6.3,
pp. 106–108 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof derives the count from reflection signs and the matching from
the stated comparison hypotheses. It leaves construction of the duality
and comparison data and the calculation of the operator scalars separate.
