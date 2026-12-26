# The initial scalar equation on a row of packetwise powers

`InitialPowerStatement` specializes the initial calculation of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
§7.3, printed pp. 126–129, to the data of [StarPowerRow](StarPowerRow.md).
It gives `c.X.Almost P → c.X.D.Equation` for the parabolics $P$ on the
given row. Both the segment labels and the tempered labels belong to
that row. No equality with a globally prescribed system of labels is
assumed.

The field and packet hypotheses are the projection and field exchange
statements, surjectivity of the chosen Weil basis, packet coordinates,
closure under swap, constancy of the sign in a family of given degree
parity and the cuspidal trace identity. The geometric hypotheses are
[InitialChosen.Table and InitialChosen.Routes](InitialChosen.md) for
this row with the degree of the index as bound, negative Jacquet models
with the same parabolics, and a tower on those models. The full lines,
commutation and movement are required for the specified classes, with
movement on nonzero retained columns. This reduction leaves these
geometric data as inputs.
