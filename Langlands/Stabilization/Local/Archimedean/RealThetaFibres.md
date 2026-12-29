# Composition of real endoscopic theta maps

`RealThetaFibresStatement` isolates the finite regrouping in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.7.2(i), pp. 1103–1104,
and the subsequent subtraction IX.7.4(2), p. 1108. The latter passage refers to
7.2(ii). The K-space composition used in the subtraction is displayed in 7.2(i).

Fix a real K-space and a Levi. The finite ordered set `L` models the intervening
Levis, bottom the fixed Levi and top the ambient K-space. Write `C.Q` for the
input space and `V i` for the almost compact spaces in compatible coordinates.
The index `e : J` runs over the elliptic data at the bottom. For each `e`, `F e`
provides the first compact map with values in `Z e`, formed by summing stable
maps on simultaneous transfers. `RealThetaFibres` supplies the projection of
ambient parameters to the data `s : U i` of the intermediate Levi, the index
`m` of the bottom datum and compatibility of the ambient coefficients with the
index ratios in `Weighted.LeviProjection`. Elliptic Levi indices are nonzero.

For fixed `e`, `tr i s` transfers a Levi input to `Y i s`. The linear map `S i s`
is stable rational theta to the bottom datum. The value `η i s t f` represents
stable compact rational theta on the transfer to the group attached to `t`
when `t` projects to `s`. Two identifications enter as hypotheses.

* `Expands` gives the stable composition of IX.7.2(ii) on each ambient
  endoscopic group in the form used after its remark, with descent to stable
  inputs and indexing by the elliptic projected Levis already made.
* `Assembles B'` gives the transfer of compact rational theta `B' i` at each
  elliptic `s` as the sum of `η` over its fibre with the intermediate factors.

The first conclusion is (1) of IX.7.2. The first compact map is the sum over
`i` of `lower i` applied to `B' i f`, where `lower` is the rational first map
formed from `S` on the Levi transfers with the lower factors. If the transfers
at the bottom jointly separate points and identify `c'` and `Q' i` with the
corresponding first maps, it follows that
\[
 c'(f)=\sum_i Q'_i(B'_i(f)).
\]
Here the primed maps denote endoscopic maps. The ordinary composition for `c`,
`Q`, `B` (IX.5.12) is an input. Suppose bottom and top are distinct, both
bottom rational maps are the identity, the compact rational maps agree above
bottom, and the rational maps agree below top. Then
\[
 c'(f)-c(f)=(B'_\bot(f)-B_\bot(f))+
 (Q'_\top(B_\top(f))-Q_\top(B_\top(f))).
\]
With `B ⊤` the inclusion of compact inputs this gives the two rational
differences of IX.7.4(2). The statement works with the indicated maps and
identifications as data. It neither constructs the transfer coordinates nor
establishes stable descent or the induction hypotheses.
