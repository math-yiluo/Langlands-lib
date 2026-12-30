# Recovering graded characters from traces

For a monoid \(W\), a positive integer \(d\) and a homomorphism
\(\chi:W\to(\mathbb C,\cdot)\), `GradedTrace.encode` is the
multiplicative function
\[
   (t,w)\longmapsto t^d\chi(w)
   \qquad (t\in\mathbb R,\ w\in W).
\]
Evaluation at \((2,1)\) recovers \(d\), and evaluation at \((1,w)\)
recovers \(\chi(w)\). `GradedTrace.eval` sums the encoded functions
over a list of pairs.

`GradedTrace.perm` shows that this sum determines the list up to
permutation. Indeed, distinct pairs give distinct monoid homomorphisms
on the product. These functions are linearly independent by
`linearIndependent_monoidHom`. Apply a linear left inverse of the map
forming linear combinations. It takes an encoded term to the corresponding
unit vector. By induction on the list, each coefficient of the recovered
vector is the multiplicity of the corresponding pair. Equality of all
coefficients gives a permutation. `map_perm` transfers this permutation
to any two lists of labels whose outputs agree on matching pairs. Its
proof removes one matching occurrence at a time.

## Complex walls

`Wall.Position.complexTrace` takes a list of complex Weil blocks with
positive degrees. It weights the sum of character values in each block
by \(t^d\) and adds over the blocks. This is `GradedTrace.eval` on the
flattened list of lines with their degrees.

`ReadsComplex` requires slope \(d\), angular type \(|k|\) for the
character \(z^k\) on the unit circle, and offset \(s\) for the value
\(\exp(2us)\) at \(\exp(u)\) on the positive real subgroup. These tests
recover the affine position of a complex character by `weight_of_values`
and `exponent_eq_iff`.

`expansion_of_complexTrace` assumes a second list of graded
multiplicative functions with the same trace for all \(t,w\), and a
position passing these tests for each occurrence in the second list.
The direct complex expansion at slope one and offset zero gives the
positions of the flattened first list. Applying `map_perm` and then
`Expansion.perm` gives the expansion in the order of the second list.
This argument uses no distinctness assumption on the characters or
on their degrees.
