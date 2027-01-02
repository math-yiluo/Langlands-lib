# Removing the maximal term at the auxiliary occurrence

`DescentActualRemainderStatement` expresses the geometric part of the
subtraction in Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.9.7, pp. 931–932. It uses the normalized
pair weights of VII.5.1 and the component argument of vol. 1,
III.6.1–2, pp. 375–382.

For a fixed presentation `R` take `L : Auxiliary R.U R.W`. The
expansion uses exactly `L.system`, `L.parameters` and `L.index`.
`Data` fixes the places, centralizers, chambers, torus refinement,
parent pair, particular maximal datum and distinguished admissible
triple `z₀`. The type of triples is equipped with a finite enumeration.
The rows depend on the auxiliary test and are defined on the complement
`Other` of `z₀`. In particular no membership of the pair of maximal
tests in the submodule of matching germs is imposed.

`Inputs` requires the particular host, a normalized pair in the fibre
of `L.z` with full centralizer, membership of the chosen triple in the
maximal datum class, the raw lift properties and a geometric incidence
for each remaining row. The chamber, multiplicity, saturation and
underlying geometric statements are hypotheses. The result makes the
parent fibre and its `fix` group singletons. `weight` is the child
centralizer Weyl order at each triple. At `z₀` it equals the parent
centralizer Weyl order. For each comparison, `Weights` converts the
individual Weyl equivalence into the same cardinal formula at the
projected index. `Projected` follows the deleted triple through the
profile bijections.

For `h : X.Result` the term `X.remainder h.proper` has type
`DescentMaximal.Remainder L M`. Its index is exactly `X.Other` and
its row and weight are the given row and the restriction of `X.weight`.
Two different indices with the same descended datum or the same
presentation still count separately. The component assertion applies
to any realized incidence, including at `z₀`. The separate evaluations
of the maximal term on `R` and the scalar descent identities are
outside this geometric assertion.
