# Vanishing from the last member of a segment

The theorem `mixedAbsent` proves `MixedAbsentStatement`. Fix a missing label
$\rho$ and a length $d \ge 2$ with $(\rho,d)$ not in the parameter of the
occurrence. Write $\tau$ for `D.seg ρ d` and $b$ for the tempered block
$\iota(\rho) \boxtimes S_d$. The proof shows that the symmetric twisted
derivative along $\tau$ kills the twisted character of the GL head `row.Y`. The
transfer in `row.transfer` sends the packet vector to this character, so the
derivative of its transfer is zero. The proof has three steps.

## The block is absent from the GL list

The multiset equality `row.labels` and injectivity of $\iota$ show that $b$ is
not among the tempered blocks `row.blocks`: if it were, its pair $(\iota\rho,d)$
would be the image of a pair $(x,n)$ of the parameter, and then $x=\rho$ and
$n=d$.

## Deletion at the last member (`MixedAbsent.deletion`)

`TemperedBlock.segment_injective` shows that the segment of $b$ is not among the
segments of the blocks. All of these segments have center $0$
(`TemperedBlock.common`), so `CommonCenter.avoid` shows that no listed segment
has the same last member or the same base as the segment of $b$. Then
`variablesOf_miss` shows that the end derivation at the last member kills the
monomial `variablesOf` of the multisegment.

Centered segments are pairwise unlinked (`CommonCenter.unlinked`), so
`simpleClass_of_unlinked_head` and `simpleHeadProduct_class` identify the class
of the Langlands head with the class of the induced representation of the
segment product. `evaluation_induced` writes this induced class in the graded
Grothendieck group as the evaluation of `variablesOf`. By
`dualDeletion_special`, the Aubert-conjugated deletion `dualDeletion` at the
last member sends this evaluation to the evaluation of the end derivative, which
is zero.

## Ordinary vanishing (`MixedAbsent.ordinary`)

Let $n = d+m+d$ be the degree. The cuspidal realization in `row.last` of the
last member by $\tau$ lets `dualDeletion_jacquet` identify the deletion with the
left Jacquet projection by $\tau$, so this projection of the head class is zero.
The first ordinary symmetric derivative is `outerProjection` composed with the
Jacquet module (`ordinaryDerivative_eq`), and it factors through this
projection in both cases:

- If $m>0$, transitivity of normalized Jacquet functors (`nestedJacquet_eq`)
  and `project_nested` factor `outerProjection` through the left projection by
  $\tau$.
- If $m=0$, the degree is $d+d$. The hypothesis `row.lower` supplies a cuspidal
  realization of the conjugate dual of $\tau$, and `outerProjection_zero` writes
  `outerProjection` as the map `lossAt` after the left projection.

In both cases `ordinaryPower` of order one vanishes on the head class.

## Conclusion (`mixedAbsent`)

The head `row.Y` is simple, and with the twisted extension `row.twist` it has the
twisted character `simpleCharacter`. Ordinary vanishing holds at every rank $j$
with $n = j + 2d$, so `totalCharacter_vanish` at order one and `divided_one`
give vanishing of `totalDerivative` on this character. The stable subspace
required by `TableJacquetData.AbsentTransfer` is `ofCharacterTransfer` applied
to the injective transfer `row.transfer ρ d`, which commutes with the
derivative. It contains the packet vector, and the prescribed image of that
vector reduces the required equation to the vanishing just proved.
