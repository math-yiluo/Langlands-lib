# Binary tables for the cyclic row induction

`parahoricOrderSliceBlockShape_eq_singletons_iff` identifies a singleton restricted shape with a binary column in the table of a minimal representative. The restricted jumps form the decreasing step function of that column. Its level shape has singleton blocks exactly when every positive entry is one.

`parahoricOrderSliceRowTableCount` counts the minimal representatives for an induction with \(r\) equal blocks, when each block of the test shape has size divisible by \(r\). In the table with the test shape indexing the columns, each column is positive with \(r\) entries bounded by one. Its sum must therefore be \(r\) and its entries must all be one. If every test block has size \(r\), equality of the total ranks gives the required number of columns and the all-ones table has the prescribed margins. The table equivalence gives the unique minimal representative. A test block of any other size forces the count to be zero.

This is the binary table count in Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, Canadian Journal of Mathematics 43 (4) (1991), V.12, p. 879. Lean's `tablesEquiv` uses the transpose of the row and column convention in this count. [Paper](https://doi.org/10.4153/CJM-1991-049-5)
