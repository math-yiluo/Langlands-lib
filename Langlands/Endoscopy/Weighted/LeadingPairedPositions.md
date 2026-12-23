# Simultaneous evaluation at the leading positions

In Waldspurger, *Endoscopie et changement de caractéristique, intégrales orbitales pondérées*, §6.9, pp. 1805–1807, the position expansion precedes the decomposition of the weight into face terms. Here the original test is already invariant under the full residual group. The aim is to obtain separate formulas for its two orbital integrals using the same finite indexing and the same test in each corresponding pair of terms.

`CommonModel.leftAt` and `CommonModel.rightAt` equip the two inherited charts with the two full fixers of a common residual model. Both use that model's single residual group and grade action.

`leadingPieces_of_positions` proves `LeadingPiecesStatement` assuming `LeadingPositionsStatement`, `CommonModelStatement`, `HeightLawStatement`, and the instances of `LeadingTestStatement` and `PositionLieStatement` for the two fields. The special base points provide maximal split apartments for the leading centralizers. The simultaneous list then supplies positions, group representatives and common grade maps $\tau_i$. Restriction of the transport gives admissibility at each new position. Applying the common model hypothesis there supplies the full fixers. The first part of the height law, using finiteness of the restricted grade, identifies their volumes.

The proof invokes `Aligned.sum_positions` twice, using `LeadingInput.converges` in each field. The two leading grade points are both represented by $(Z,0)$, so both tests are $y\mapsto\varphi(\tau_i((Z,0)+y))$. This gives both integrability assertions and the two sums with the discriminant multiplier divided by the respective fixer volume. No equality between the remaining weighted integrals is used.
