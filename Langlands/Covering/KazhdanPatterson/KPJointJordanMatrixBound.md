# Variation of the Jordan orbit in archimedean matrix coordinates

`jordanArchMatrix` projects an adèlic invertible matrix of size two to
its infinite components and takes the underlying matrix in the mixed
real and complex algebra. It is a continuous monoid homomorphism.

Fix a scalar $a\in K^\times$. Write $A_a(y,k)$ for the image of the
adèlic Jordan orbit with shear $y$ and compact conjugator $k$. The
estimate `jordanArchMatrix_bound` gives $L\ge 0$ such that

$$
  \lVert A_a(y-b,k)-A_a(y,k)\rVert \le L R
$$

whenever $R\ge 0$ and $\lVert b_w\rVert\le R$ at every infinite place
$w$. The estimate holds for all $y,k$ and puts no restriction on the
finite components of $b$.

The embeddings of the completions into the real and complex factors
are isometries. The product and supremum norms therefore bound the
mixed coordinate of $b$ by $R$. Subtracting the two shear matrices
leaves only the upper right entry, the negative of that coordinate.
The row sum formula bounds the operator norm by $R$. Finally the two
matrices flanking the shear depend continuously on $k$ for fixed $a$.
Compactness bounds the product of their norms, and submultiplicativity
gives the asserted estimate.
