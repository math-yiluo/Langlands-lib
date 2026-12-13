# Transferring bounded matrix traces

Suppose a ring map $q$ from a product of fields $K_i$ to a field $L$ has
kernel the sequences vanishing along an ultrafilter. One example is the map
to the complex numbers in `ComplexUltraproduct`. Applying $q$ to each entry
of a family of square matrices defines `matrixUltra`. It preserves addition,
multiplication and the identity and commutes with trace. Families which agree
along the ultrafilter have the same image.

Let $R$ be a ring with integral basis $b$ as an additive group. Suppose a
ring homomorphism $j$ to an $L$-algebra $A$ maps $b$ to an $L$-basis of $A$.
Any ring homomorphism from $R$ to an $L$-algebra extends along $j$ by linearity.
Indeed, the extension agrees on $R$ by the integral basis, and checking
multiplicativity on pairs of basis vectors suffices by bilinearity.

`eventually_matrix_trace_eq_zero` applies this observation to a finite sum of
basis vectors with coefficients lifted through $q$. Suppose the sum in $A$
has zero trace in all matrix representations of sizes at most $d$. For each
$i$, take any ring map from $R$ to a $K_i$-algebra $D_i$. Then along the
ultrafilter the corresponding sums in $D_i$ have zero trace in all matrix
representations over $K_i$ of sizes at most $d$.

For fixed size, a failure would give ring maps from $R$ into matrices with
nonzero weighted trace on a set belonging to the ultrafilter. Extend their
values by zero elsewhere. Applying `matrixUltra` gives a ring homomorphism
on $R$ since each ring law holds on that set. Its extension to $A$ has
nonzero trace on the given sum by the kernel condition, a contradiction.
Intersecting finitely many sets deals with all the sizes at once.
