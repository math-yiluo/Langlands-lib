# Induction with a single marked GL block

`MarkedRoute` is an internal sufficient condition for using the positive presentation branch of `TraceRoute` at a parameter with a presentation of length one. It uses the matrix model of `MarkedMatrix` and separates the analytic inputs for principal transfer, residual descent, and the separated pair.

## Descent of the action

`ReflectionScalars` requires the paired reflection to be the identity for a block of bad type. For a good block equal to a residual block, it requires the residual pairing at that block on each occurrence. For fresh blocks both requirements are vacuous. In `ReflectionScalars.descent` the permutation group of one position is trivial and any two positions agree. For the remaining relation with a residual generator, choose an occurrence of the specified support class and apply the residual action law. The reflection criterion of `ReflectionDescent` then gives descent to the component group.

## Ordered tests

`PairInputs` supplies ordered cuts with geometry and kernel rows, generated reference charts, principal descent for each residual representative, exchange data for representatives outside the chosen orientation, and agreement of the traces from **other** positive presentations with the marked trace on overlap tests. These data may depend on the principal relations through the current degree.

`PairInputs.comparisons` first evaluates one matching pair for each overlap test at a padded representative. Principal descent and the residual ordered relation give the residual occurrence form on the contracted test. The matrix trace formula for the padded representative gives the same value for the marked packet. Now `ReflectionComparison.all` treats separated representatives by the single reflection and reaches the other orientation by exchange. The dimension law for conjugate duals gives the required central determinant identity. Replacing the packet distribution by the marked trace supplies the remaining comparison in `MarkedComparisons`.

## Order of induction

`MarkedRoute.run` uses the normalized induction operators, unitarizability of the proper inductions and the descended action to construct a simultaneous marking. Assignment of this model to the packet is a hypothesis. The residual parameter has strictly smaller degree. Its principal relation and the principal contraction give the ambient principal identity before the conditional ordered inputs are used. With principal relations available through the ambient degree, the previous comparison and the residual ordered identity supply the second stage of `Models.route`. The function witnessing `TraceRoute` is `markedValue`.

`LocalSystem.marked_stage` obtains the two residual relations from the lower degree claims, unitarizability from the proper induction theorem with the tower strings, and the dual dimension identity from those strings. The result still assumes the two induction trace statements and `MarkedRoute`, including the matrix chart, assignment, contraction, reflection comparison and conditional ordered inputs. It does not establish the analytic transfer identities or existence of these data.
