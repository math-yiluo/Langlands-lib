# Proof by the two inner presentations

The theorem `mixedComponentComparisonRows` proves `MixedComponentComparisonRowsStatement`, which is the component-tempered form of the mixed step in §7.6 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*. The proof follows the inner dichotomy used for [`ComparisonRows.mixed`](MixedComparisonRows.md). In the ordinary branch it uses the component forms of the rows, `MixedComponentScalar.FamilyRow` and `MixedComponentLift`. In the plane branch it uses `Conditions.ComponentRows`. The proof applies the hypotheses of the statement and introduces no other assumption.

## Common set-up

The tensor range hypothesis, applied to the tensor catalog, the packet coordinates, semisimplicity and the ordinary determinants, gives `StandardRange (L.table K)`. The statement `starCatalog`, applied to the packet coordinates and the block models of the tensor catalog, gives the block trace catalog. The binary parameter statement gives `BinaryTempered` through `binaryTempered`. The key hypothesis gives a pair `P` of smaller presentations with the given names. The second presentation has exactly one GL position (`P.one'`), which is used as the index `j`. `innerAlternative` at `j` then separates two cases.

## Ordinary inner presentation

The private theorem `ComponentOrdinaryRows.mixed` treats this case.

1. `counts` applied to the smaller packet input gives realized counts `N` and `H` for the two outer presentations. The key `P.y` presented by `P.q` has smaller degree than the original key (`P.group`, `P.smaller`). The rank change of the inner presentation writes the degree of `P.y` as the inner degree plus a natural number, so the inner key also has smaller degree. The compatibility part of the same packet input then gives counts `Z` and a realization for the inner presentation.
2. The ordinary rows at these three realizations give the existence inputs and a family row `R`.
3. Both diagonal keys `R.d` and `R.e` are tempered parameters (`R.diagD`, `R.diagE`). The group of `R.d` is that of the smaller residual key, and the group of `R.e` is that of the smaller outer key `P.y`. The residual degree is at most the degree of `P.y` (`P.q.balance`), and that degree is below the original one. So both degrees lie between the residual degree and the original degree. Both group kinds equal the residual kind; for `R.e` this follows from `P.q.same`. `MixedPlane.notBinary` therefore shows that neither diagonal group has abelian index two.
4. The private lemma `temperedAt` turns component temperedness into temperedness of members. `L.ComponentTemperedInput c.key.G` applies at a tempered key of degree at most the original degree. Through `componentSubset_iff` it gives `ComponentTemperedMembers`. Away from abelian index two, `componentMembers_iff_of_not_abelianIndexTwo` identifies these with `TemperedMembers`.
5. The order and realization comparisons of the row, at these two member statements and the finite action from the normalization of `P.p`, are the inputs of the component lift family statement. Together with the lift lemmas, case (c), the packet input, the standard range and the block trace catalog, they give the data that `starPacketC` turns into `StarPacketMixed` for `c.X`. Its `equation` field gives `c.X.D.Equation`.

## Split plane

Otherwise `innerAlternative` supplies inner keys `D`. Their base group is `Index.splitEven 0` and their inner group is the split plane `Index.splitEven 1`. The GL block has dimension one, the outer case has $b=1$ and $d=t=2$, and the discrete base of the replacement is empty.

These data form `Conditions P D`. The other fields are the standard range, the line parity from the tensor catalog (`LineParity.of_tensor`), the binary pairing statement, `BinaryTempered`, the binary bound, the trivial endpoint, component temperedness and the normalization of `P.p`. By `mixedDegree` the residual degree is at least two. It is at most the degree of `P.y`, which is at most the original degree. So $2 \le$ the degree of `c.key.G`, and component temperedness applies at the split plane. `Conditions.good` and `InnerKeys.goodLine` carry the good type of the GL block to the plane. Then `InnerKeys.weight` combines the binary input, parameter and table statements to give a weight on the identity component.

The plane rows of the hypothesis apply at the forced lengths, the empty base, this `D`, these conditions and this weight. `Conditions.mixedComponent`, with the component step lemmas, $d=2$, case (c), the packet input and the block trace catalog, turns them into the degree bound, `StarPacketMixed` and the scalar equation. The proof keeps the last two.
