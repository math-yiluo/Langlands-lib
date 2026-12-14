# Exterior minors in a pair of ordered blocks

The coefficient inclusion in the argument for (12) in Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, I.7, p. 630, motivates this exterior-power calculation. `TranslationSplit` describes two increasing embeddings of coordinate sets with every left coordinate before every right coordinate. `join` concatenates the increasing enumerations of exterior basis indices of degrees $p$ and $q$.

`TranslationSplit.RealTranslationBlockMinorsStatement` assumes a complex matrix sends each of the two coordinate spaces into itself. On the columns indexed by joined subsets, its matrix of minors of order $p+q$ has support on joined rows. The entries there are the products of the two block minors of orders $p$ and $q$.

The proof reindexes the determinant on a sum of finite types and uses the determinant formula for a block triangular matrix. For support, any nonzero determinant has a nonzero permutation term. The row assignments of the first $p$ columns give $p$ distinct left coordinates, and those of the last $q$ give $q$ distinct right coordinates. Their union exhausts the row subset. The argument allows either degree to be zero.
