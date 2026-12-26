# Evaluation on pinned Lie cocharacters

`ShiftedClass.PinnedChart.AmbientCoordinates` specifies how the upper Lie torus and its pinned cocharacters map to the ambient torus. It is the coordinate input for the character comparison in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4, equations (5)–(6). The result is derived from `ShiftedCharacterDiagram`, `CoveringLevi.PinnedLieTarget` and `ShiftedRationalLifts`.

Write $l$ for the identification of the ambient lattice with the geometric cocharacters, $f$ for the diagram map from the upper lattice, and $s$ for the ambient dual element of `Relation`. Assume that the ambient dual element evaluated at $l(y)$ is the diagram parameter at $y$. The condition `lift` says that the image of an extended upper cocharacter $x$ along the two stabilizer maps is $l(f(x))$.

`projected` tests the restricted adjoint point on the extended cocharacters, which exhaust the upper geometric lattice. The adjoint identity and commutativity of the covering square give $s(l(f(x)))$. By `dual_apply` this is the pinned dual point evaluated on $x$. Thus `lie_character` identifies the pinned orbit character with the required Tate character.

`diagram` uses the splitting field already supplied by the chart. For the given pinned torus, Weil torus and phase, it requires surjectivity onto the Galois group of this field and inflation compatibility there. `weight_eq` then identifies the weight for inverse transport with the restriction of `Relation.omega` to the lower group. In `factor_point`, the ambient character is evaluated on the image of the exact transporter used to define the point of the refined integral. These identities concern the parameter character and do not address the absolute scalar of the transfer factor.
