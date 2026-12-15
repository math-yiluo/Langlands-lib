# Matrix corners of a principal left ideal

`CrystalPeriod.RightImage` describes a representation of a product of square matrix algebras over a field by an injective equivariant linear map into the regular module. Its image is required to be the image of right multiplication by a fixed element $m$. This formulation allows one to compare a tangent multiplicity with a rank computed on the right of a period lattice.

`RightImage.corner` shows that the image of the diagonal matrix unit in position $i$ at label $s$ has dimension equal to the rank of $m(s)$. The proof maps this image into the regular representation, where the matrix unit retains only row $i$ of the factor at $s$. That row is an arbitrary row vector multiplied by $m(s)$, and each such vector can occur since the matrix before multiplication is arbitrary. Inserting a row in one position is injective, so the resulting dimension is the rank of the transpose of $m(s)$, equal to its rank.
