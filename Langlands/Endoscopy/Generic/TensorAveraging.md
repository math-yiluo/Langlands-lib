# Independent outer averages at a split

`TensorAveragingStatement` is an auxiliary transfer step for the connected
packet comparison in AGIKMS, arXiv:2410.13504v3, Appendix D.3, pp. 183–184.
It accounts for the independent averages in `ClassicalPacket.averagedMatching`
used for the outer actions in the setting of Remark 1.6.2, pp. 22–23.

Fix the three classical packets, their coordinates, a common additive
character, the three germ models and a tensor expansion of the two factor
models. Assume the coordinate involutions admit `OuterLift`s. For each
index $i$ of the matching system take a source row $Y_i$, two factor rows
$Z_i,Z'_i$, and a product row $W_i$ whose distribution is the tensor of
the two factor distributions.

`TripleTransport` requires a common destination index $j$ for the three
individual rows at $i$. The two factor rows must admit `RowTransport` to
the rows at $j$ with multipliers $z,w$, while the source row must admit
transport with multiplier $zw$. Require this once for the source and first
factor involutions with identity on the second factor, then separately for
the source and second factor involutions with identity on the first.

Assume `TransfersTo` for the given scaling sequence, transfer factors and
`LieMatches Y W` with group matching evaluated on the lifted source test
and the product test in connected coordinates. The conclusion is the same
transfer assertion with a single outer average on the source and independent
outer averages on the two target variables. The unaveraged transfer law
and the row transports are hypotheses.
