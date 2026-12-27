# Adjacent blocks of transported words

The normalization comparison in Mœglin–Waldspurger I.6.3 (13) motivates the use of torus cochains here. This module applies the rank-two calculations proved in `AdjacentCorner` to geometric or dual representatives constructed from two normalizer words. `Words.ChamberWords` records both words in a chosen chamber and their ratio after the change of labels. `chamberWords` constructs this data from two absolute sections with compatible labels and chamber elements by `ratio_change`. `changed` is the corrected cochain and point in that chamber.

On the positive side `Adjacent.Transport` describes the action on a common source vector. The ambient word carries it to coefficients $ρ(c)$ and the transported inner word to $c$, with $ρ$ the corresponding action on the two root coordinates. `Transport.fixes` uses injectivity of the family of vectors to deduce $R(y)c=ρ(c)$, where $R$ denotes the pair of root evaluations and $y$ the ratio. If the shift $u$ makes $R(u)c$ equal to the fixed tuple $(d,d)$, applying $ρ$ to that equality shows that the shifted ratio has both root values one.

* `ChamberWords.positive` uses the specified symmetric-square lifts, the twist and scalar equations, and the transport hypotheses for sign-preserving elements of the centralizer. It gets the unshifted ratio from `Matrices.positive` and the changed cycle from `Words.chamber`. `Action.supported` then gives a single shift with trivial reflection value and the point and centralizer support conditions.
* `ChamberWords.negative` uses the specified corner lifts and `Matrices.negative`. The distinguished root value must map to the tuple of minus ones, and the correcting coroot must factor through the highest coroot. `corrected_corner` gives the residual second-coroot factor with its distinguished auxiliary coordinate.

These results use explicit action, regularity and matrix inputs. They describe the two sides of a reflection test before the pairing calculation.
