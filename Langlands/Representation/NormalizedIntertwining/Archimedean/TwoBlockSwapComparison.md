# Coordinates for the archimedean two-block interchange

Let the source block sizes be \(m=r+1\) and \(n=t+1\), and let \(\sigma\) exchange them. Over either archimedean field, `inversionRectangle` reads the inversion coordinates of \(\sigma\) as an \(n\)-by-\(m\) matrix. Its rows come from the second source block and its columns from the first source block.

The comparison uses the unipotent coordinates and inverse Tits lift in the Library's `Archimedean.Basic` realization of the standard local intertwining integral. Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale Supérieure 22 (1989), 605–674, §I.1, pp. 606–607, describe the normalized local induction and distinguish the unnormalized and normalized operators. Their §II.1, pp. 643–644, describes the global compact picture and local normalization factors. The paragraph preceding Lemma III.1, pp. 649–650, explains the finite product of local operators in the global action.

The inverse unsigned coordinate permutation is `openCellWeyl`. The inversions contributing to the Tits exponent of a coordinate in the first block are exactly the \(n\) coordinates of the second block. A coordinate in the second block contributes no such inversions. Thus `openCellWeyl` is the inverse Tits lift multiplied on the left by \(\operatorname{diag}((-1)^n I_m,I_n)\).

For the unipotent matrix, the proof compares all four block rectangles of the inversion radical and `openCellUnipotent`. Reindexing the inversion coordinates and grouping them into rows preserve the entrywise product measures. Left translation by the central Levi sign commutes with right derivatives and right translations. The sign normalizes the unipotent radical and commutes with every Levi element, which preserves the defining covariance conditions of the induced function.

`integral_openCell_eq_intertwiningIntegral` evaluates the unsigned integral against the signed translate using `IsIntertwiningIntegral`. The coordinate change carries the entrywise product measure to the product over inversion coordinates with factor \(1\).
