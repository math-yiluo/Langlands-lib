# Repeated rotation tables and scaling by the twist order

`CyclicRotationTableScalingStatement` gives the two operations on tables used in the rotation trace calculation. Removing the zero entries of a repeated column gives the repeated shape of the column with its zeros removed. For row and column margins scaled by a positive integer `r`, tables with entries in `{0,r}` correspond to binary tables with the original margins.

For repetition, the segment index of a coordinate is computed from its copy number and its segment in that copy. The resulting index is monotone and has the prescribed fiber sizes. Equality of segment indices then determines the corresponding block shape. For scaling, multiplication of every entry by `r` scales both margins. Entrywise division by `r` is its inverse on the specified tables and preserves the unscaled margins.

[Waldspurger, IV.3(i) and V.11, pp. 863–865 and 877–878](https://doi.org/10.4153/CJM-1991-049-5)
