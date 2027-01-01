# Sampling mixed transfer in two variables

Let $P_x$ and $Q_x$ be two families of finite formal sums of tests, indexed by an arbitrary set $X$. The tests on the two sides can belong to different spaces. Write $A_a(y)$ and $B_b(y)$ for their pure rows on a common domain $Y$. Consider the equations
$$
\sum_a P_x(a) A_a(y) = \sum_b Q_x(b) B_b(y).
$$
`FamilySamples.grid_iff` gives conditions under which checking these equations on one finite rectangle $U_i,V_j$ is equivalent to checking them for every $x,y$.

* `FamilySamples P Q U` means that pairs of linear forms agreeing on the selected pairs of sums agree throughout the family. The forms are specified by arbitrary scalar values on pure tests.
* `RowSamples s u A B V` means that equality of row sums at the $V_j$ implies equality as functions on $Y$ for any pair of coefficient vectors supported in $s$ and $u$.

Given both properties, only the supports at the selected $U_i$ need to lie in $s$ and $u$. First apply the row condition separately at each $U_i$. At each $y$, evaluation then gives two linear forms to which the family condition applies.

## Existence and bounds

Both selections come from `Mixed.sample_span` in `MixedProductSampling`. It recovers functions in the span of finitely many generators by the same linear combinations of evaluations. Thus equality at the selected evaluations implies equality on the whole domain.

For `exists_rowSamples` take as generators the pure row functions indexed by the disjoint union of the two support bounds. Any allowed sum belongs to the span by closure under scalar multiplication and addition. For `exists_familySamples` assume common finite support bounds for the entire family. Take the functions $x\mapsto P_x(a)$ and $x\mapsto Q_x(b)$ as generators. The proof expands each linear form over the full support bound, so the coefficients of this expansion are independent of $x$. In either construction the length of the list is at most $|s|+|u|$ for the bounds used in that construction. The domains themselves need not be finite.

`FamilySamples.exists_rows` specializes the criterion to `Mixed.RegularAgreement` for real and finite nonsplit places, using the mixed transfer rows and torus evaluations at regular rational points in a finite window. Given a family selection, one can use tighter support bounds for those selected members when choosing the rational rows. The sampling argument is linear and requires neither openness of the window nor Haar hypotheses for the real measures.
