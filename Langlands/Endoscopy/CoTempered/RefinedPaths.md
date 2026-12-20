# Both paths of the diagram under refinement

In AGIKMS, §6.5, the two routes from the sorted induction use the same column of intertwining maps. For the application of Lemma 6.4.3 the selected standard module is seen by first grouping the zero exponents together. `RefinedCompact` relates the compact diagram at zero to this description by induction in stages.

Let $s$ denote `source`, the expansion from the coarse sorted model to the finer induction followed by the inverse of the supplied fine coordinates. Let $t$ denote `target`, the coordinates on the Weyl translate taking values in the coarse translated induction. For the normalized sorted operator $R$ in coarse coordinates and the compact map $R_2$ at zero the hypothesis `topZero` is
$$t R_2 s = R.$$
`extend` induces the given Levi extension $e$ on the coarse parabolic. Thus `translated` is $s\operatorname{Ind}(e)t$ on the whole translated space. Applying it to $R_2s$ gives $s\operatorname{Ind}(e)R$, which proves `top`.

At the other end, `image` passes through the binary model of the packet induction and uses the inverse of its compact Levi coordinates. Cancelling the latter gives `paired_eq` from the specified packet comparison. Changing the endpoints of the left column by `source` and `image` gives `vertical` by cancellation of the image coordinates. Both intermediate inductions stay fixed.

`paths` assembles `StarPaths` using these three equalities. The maximal operator comparison transports injectivity, the tensor slice formulas give the paired models, and the diagram regularity statement applies to the supplied admissible steps and regular arrows. The block, reflection, upper line, reordering and integral hypotheses are inputs. `marked` uses this same column in `StarColumn`. It obtains the reordering comparison from the flag conditions, the actual integral and its nonzero normalization via `SortedModel.Refined.compact_reordering`. It takes the action on the sorted pieces and the middle summand, the Jacquet data and equality of Jordan–Hölder factors as hypotheses. These constructions do not establish the existence of the families or their comparison data for classical groups.
