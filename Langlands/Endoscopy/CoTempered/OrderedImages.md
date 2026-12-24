# Applying a signed complex to a matched induction

`OrderedImagesStatement` relates the label computations for the signed Euler formula to the functor on the full induced representations in the co-tempered swap. It is an internal consequence of concentration, restriction to a direct summand, and the component correction from split center ranks.

First, for a label with `LabelTerms` at degree $m$, the conditions `ExactTerminal` on the same input and complex at degree $n$ imply $m=n$.

Next, fix a pair of presentations and a residual occurrence correspondence. Use the canonical identification of the full groups coming from equality of their catalog indices. `OrderedImages.Comparisons` requires one signed complex, split center ranks and subgroup measure. It requires the signed Euler computations on every old label and, for each residual occurrence, exact terminal data on the old induction with an equivalence of its terminal object to the new induction twisted by the center correction. It allows the degrees of these computations to vary.

Suppose the model induces the specified duality on the group and the operators are compatible on the old key. Then the old row satisfies `OrderedTerminal.Terms`, and `TerminalAction.Induces` holds for the indicated residual correspondence. In particular the corrected functor agrees with the assigned representation on every irreducible embedding. The comparison of the reflection operators on a single block is separate.
