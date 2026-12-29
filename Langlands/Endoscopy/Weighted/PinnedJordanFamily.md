# From Jordan charts to the hyperspecial scalar

This is a conditional form of the alternatives in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4(i)–(ii), pp. 154–155. `JordanFamily` supplies the surviving classes and full transfers together with a `JordanChart` for every twist. The family may depend on the Jordan decomposition.

`JordanFamily.cancellation` treats a decomposition with no integral position. The pinned torus criterion for positioning forces ramification at the first vertex. Triviality of the shifted Levi star action follows from the integral centralizer model. The ambient endoscopic root formula gives neutral root matching in every Jordan chart. These yield a nontrivial multiplier on each twist and the permutation argument makes the transferred sum vanish.

For a nonzero row, compactness and existence of a match give a regular fibre and a Jordan decomposition. On any decomposition without an integral position the torsion diagram locus must still be nonempty, since otherwise the row vanishes. Here the assumed family gives the contradiction by cancellation. `jordan_matching` then gives a descent at every integral position and existence of such a descent for each decomposition.

For `jordan_normalized`, choose a descent, use its hyperspecial lifts, and calibrate the chosen transfer via the given reduction, realization and common reference. The multiplier is one. The equality of the original weighted summand with the Lie factor uses the same embedded representative as the integral. Existence of the family in the specified case, the positioning and matching inputs, the lifts and calibration remain hypotheses.
