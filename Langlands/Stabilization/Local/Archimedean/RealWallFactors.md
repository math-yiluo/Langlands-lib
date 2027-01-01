# Central limits of transfer factors at a real wall

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.4.4, pp. 1047–1048, compare two descriptions of the same
ratio of factors. The Levi description uses `WallInversionChart.d`.
The ambient one uses a limit as the central variable tends to zero.

For a Levi row $j$, `WallFactorChart.S j` indexes the parameters
$\tilde s$ above $j$ for which the ambient endoscopic centralizer has
semisimple rank one. `Y` indexes the $y$ across inner forms, and `lift`
includes the representatives of the Levi. For fixed $j,\tilde s,y$,
`T` indexes the small corresponding regular directions
$(X_{\rm sc}[y],\bar X_{\rm sc},X'_{\rm sc})$. `pos` describes approach
to zero through central $Z$ in general position. The row and column
give the ambient regular pair on this germ, with arguments
$\exp(\xi_j(Z)+X'_{\rm sc})\epsilon_1(\tilde s)$ and
$\exp(Z[y]+X_{\rm sc}[y])\eta[y]$. Only their values on the germ matter.
`factor` evaluates the ambient K-space transfer factor there.

`Descent` is the input from vol. 1, V.4.1 (1), p. 529, specialized as
on p. 1048. The datum for the simply connected centralizer is maximal,
with factor one on corresponding pairs. Pulling the linear form back
along $\xi_j$ gives $b$, common to the inner forms. The constants
$d(\tilde s,y)$ are units and are independent of the regular direction.
The existence of the matching charts and this descent identity are
external inputs from real endoscopy.

`RealWallFactorsStatement` gives (5) for every such direction. At
`lift one` this is precisely (4). `Restriction` specifies compatible
auxiliary choices on split directions, so the two ambient factors there
are computed by the same regular Levi row on the two columns. Under
this hypothesis the statement identifies
$d(\tilde s,y)d(\tilde s,1)^{-1}$ with the Levi ratio $d_j(y)$.
In particular the quotient is independent of $\tilde s$.
