# Separation and stable descent by rank

Arthur's comparisons in *A stable trace formula III*, §§4–5 and (9.1)–(9.2), use the stability of terms for smaller groups. This module gives the corresponding induction for the discrete slices of a diagram. It isolates the comparison step from the deduction of all the lower kernel conditions.

Fix compatible radii $R$ and geometric auxiliary models $B$ with their regular row comparisons. `R.AuxiliaryStep B` asks for (9.2) at each auxiliary target level and each nonnegative radius, assuming `P.NullThrough` up to the rank of that target. At a site of rank $n$ the latter bound tests distributions on proper groups of sites of rank at most $n$. All the distributions so tested have rank strictly less than $n$.

For `AuxiliaryStep.nullThrough`, use strong induction on the rank bound $n$. For any site of rank at most $n$, each of its auxiliary targets has rank less than $n$. Apply the induction hypothesis at that target rank, then the comparison step at the translated radius. The shifts are nonnegative. The resulting comparisons on geometric unstable tests imply the grouped kernel condition via `Auxiliary.Vanishes.sliceNull`. This proves the induction for every nonnegative radius and every grouping in the parameter universe. It also gives `lowerNull` for the unsliced term.

In `difference_zero` and `stable_zero` the rank theorem turns the one-step multiplier transport into the recursive scalar action. The limit argument of `RecursiveSeparation` then applies given the strip bounds, representatives and proper Levi estimate. For the full elliptic formula, `levels` uses the same induction for the principal comparison in the quasisplit case. `weighted_slice` and `weighted` apply the resulting geometric descent at each matching test. The non-quasisplit source comparison may likewise use the proved lower kernel conditions.

These are conditional results. In particular the module does not prove `AuxiliaryStep`, the hypotheses of the separation estimates, or the extension from restricted tests to all tests of a specified group.
