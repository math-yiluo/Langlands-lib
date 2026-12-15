# Short independent columns for the real skew-Hermitian plane

For a finite-dimensional rational algebra $B$ put $A=\mathbb R\otimes_{\mathbb Q} B$.
`columnAtReal` embeds a pair of rational entries into $A^2$.
`columnDeformation` acts on $A^2$ by
$$g_{t,z}(u,v)=(t^{-1}(u+zv),tv).$$
In a product basis its matrix is block upper triangular with reciprocal scalar
diagonal blocks of the same size, so `columnDeformation_det` gives determinant
one for $t>0$. No symmetry of $z$ is needed for this estimate.

For a rational basis $b$ let `columnLattice` consist of pairs whose entries
both have integral coordinates. `IndependentColumns` means that the first
column is nonzero and the second is outside its right $B$-line.
For simple $B$ in which every nonzero element is invertible,
`exists_short_columns` gives a constant $C\geq 1$ depending on $b$ such that
for each $t>0$ and $z\in A$ there are independent lattice columns $x,y$ and
$s\geq 1$ with $s\|g_{t,z}x\|\leq C$ and $\|g_{t,z}y\|\leq sC$.

This is a specialization of `hasReciprocalLatticePairs_span`. By span induction
every vector of the real product basis lattice comes from `columnLattice`.
For a nonzero such vector one entry is the image of a rational unit. Thus
right multiplication of the column by a variable element of $A$ defines an
injective real linear map from $A$ to $A^2$. Its range has half the dimension,
and avoiding this range in particular excludes every rational right multiple.
