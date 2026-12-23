# The split logarithm from Levi block determinants

This is a matrix calculation of the character heights of AGIKMS §1.3 using `SmoothModel.log_character_splitCoord`. Write $d=[K:\mathbb R]$ and $|x|_K=\|x\|^d$. Let $P$ be a flag pair in a matrix realization with conjugate transpose as its positive involution. For a Levi element $z$, write $H=\operatorname{splitCoord}_P(z)$.

A `FlagPair.SplitBlock` through an index $i$ is a finite set $B$ containing $i$ with three properties. The split directions are diagonal, each has equal diagonal entries on $B$, and Levi matrices have no entries in rows from $B$ and columns outside $B$. Then `SplitBlock.splitCoord_apply` gives
\[
 H_{ii}=\frac{\log |\det(z_{B,B})|_K}{d\,\#B}.
\]
In particular the degree factor is two over the complex field. `splitCoord_eq_diagonal` reconstructs $H$ from a choice of such a block through every index, and `mem_zeroLevi_iff_det` says that membership in the zero Levi is equivalent to all the corresponding absolute determinants being one.

The support condition restricts matrix multiplication to the given rows and columns. This makes the determinant a continuous character on the full Levi. On a split exponential, the block is scalar with eigenvalue $\exp X_{ii}$, by `Matrix.exp_diagonal`. Self-adjointness makes $X_{ii}$ real, so evaluating the log absolute character gives $d\,\#B\,X_{ii}$. The character comparison yields the formula at $H$. Every continuous absolute character is trivial on the zero Levi. Conversely the formula with all absolute determinants equal to one gives $H=0$, so the zero Levi factor of $z$ equals $z$.

`labelBlock` uses the entire label class when `HasScalarSplit` holds. `weightBlock` works for any diagonal split part by grouping indices with equal diagonal evaluation on every split direction. Commutation with the split part forces the required zeros. For reversal forms `split_diagonal_of_rev` provides diagonality even in the split residual plane case. For the symmetric split form, `axisBlock` uses the separate preservation of the two residual axes from `ResidualPlane.mem_levi_iff`. With either choice of first axis, `splitCoord_axis` gives its height from a single entry.
