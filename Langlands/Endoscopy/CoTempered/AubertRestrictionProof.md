# Restricting the Aubert pairing and transporting tempered summands

`Langlands.Endoscopy.CoTempered.aubertRestriction` proves
[`AubertRestrictionStatement`](AubertRestriction.md). The correction character
restricts along every presentation. For an assigned packet, injectivity of the
original pairing implies injectivity of the new one. Under `PacketInput` and
`DualInduction`, the same local operators satisfy `Compatible` at the new key.

## The padded sign

Let $T$ be the sum of the infinitesimal multisets on the residual good blocks.
Write $U$ for the sum on the inserted good GL blocks, counting each GL index
once. Reindexing by `p.places` and using `p.keeps` and `p.inserts` gives the
ambient total $T+(U+U)$. Indeed, the two Boolean positions of every inserted
block have the same multiset by `AubertRow.good`.

For an old block with multiset $M$, `overlapWeight` sums the multiplicities
in $M$ modulo two over the duality-fixed classes of positive even total
multiplicity. On the support of $T$, doubling $U$ preserves this membership
test. Any class newly included has multiplicity zero in $M$. Thus each old
generator has the same weight in the two rows. `AubertRestriction.overlap_pad`
expands the padded representative as a linear combination of those generators,
uses `overlapParity_e`, and applies `parityCharacter` to the equal parities.
This argument needs neither an assignment nor a choice of induction operators.

## Pairings and summands

Write $e$ for the occurrence equivalence in the ambient assignment. At $e(j)$
the new pairing is the product of the correction character and the pullback of
the old pairing at $j$ along `X.swap.quotient`. Cancel the common character in
the group of additive characters. Pullback is injective since the quotient
equivalence is surjective. Now injectivity of the old pairing separates the
original indices, hence also their images under $e$.

For compatibility, apply the tempered clause of `PacketInput` to `X.swap.φ`.
The compatibility part of `ALIR` supplies `Nt` and `Realizes` for the tempered
presentation $q$ furnished by `DualInduction` for $p$. Let $f$ transport a
residual occurrence $d$ first along the equality of residual keys, then by the
residual assignment. If $T_d$ is the type of marked tempered summands at $d$,
the map

$$m(d,b)=e(\mathrm{Nt.matchOcc}(d,b))$$

is an equivalence from $\sum_d T_d$ to the ambient packet occurrences. For
any residual representative $s$, `Aligned` provides a tempered representative
$t$ compatible with both quotient maps. The tempered restriction equality at
$t$ and the padded sign identity at $s$ give equality of the new ambient and
residual signs at $m(d,b)$ and $f(d)$. The proof transports the residual
occurrence and character argument along the same key equality.

To build `p.Counts`, let $L$ be the new residual packet. For each inducing
class $c$ use the fiber

$$S_c=\{(d,b)\mid L.\mathrm{label}(f(d))=c\}.$$

The old residual label is injective by the bijection to the support in
`TemperedSubset`. Transport of classes, injectivity of `J.dual` and the
residual assignment preserve this property. Consequently $b\mapsto(d,b)$
identifies $T_d$ with $S_{L.\mathrm{label}(f(d))}$. Combining these fiber
equivalences with $f$ identifies the new marked occurrences with the domain
of $m$. Give each summand the label of its image under $m$.

For every class in the support choose a corresponding $d$. The ambient
assignment identifies the family of labels in `DualSplits` with the family
just constructed. Reindex the inclusions and projections by the fiber
equivalence. Orthogonality follows by injectivity and the identity for their
sum follows by reindexing the finite sum. This produces an actual splitting
for each class. Together with restriction of the signs it proves `Realizes`
for $p$. The proof uses no scalar action on summands.

## Mathematical origin

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Theorem 5.4.1 on pp. 102–103 gives the common sign correction. Section 6.3,
pp. 107–108, compares the two inductions in the maximal parabolic setting of
Lemma 6.3.2. The Lean result isolates the character and occurrence argument
for arbitrary presentations under the stated hypotheses. It takes alignment
and the direct sums of dual constituents as inputs and leaves the comparison
of intertwining operators separate.
