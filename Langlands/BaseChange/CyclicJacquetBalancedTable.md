# Prefix exponents of the equal-row Jacquet table

Take \(r\) source rows of length \(s=d+1\) and a target composition \(C\) of \(rs\) whose parts are divisible by \(r\). The table `cyclicJacquetBalancedTable` puts \(C_j/r\) entries from every source row in target block \(j\). `cyclicJacquetPrefixSize` gives the number \(x_i(k)\) of entries of row \(i\) assigned to the first \(k\) target blocks. The first \(x\) terms of the descending centered segment contribute \(x(s-x)\) to the sum of twice their powers, so `cyclicJacquetPrefixExponent` is \(\sum_i x_i(k)(s-x_i(k))\).

`cyclicJacquetBalancedTable_unique` proves that a table with all the equal-row prefix exponents must be the equal-row table. For each prefix, the column margins fix \(\sum_i x_i(k)\). If \(y\) is the common prefix size in the equal-row table, equality of exponents gives \(\sum_i(x_i(k)-y)^2=0\). Thus every prefix size is \(y\), and subtracting adjacent prefixes gives the individual entries.

This is the arithmetic of the central-character separation used for the equal-row summand in Waldspurger, *Sur les intégrales orbitales tordues pour les groupes linéaires : un lemme fondamental*, Canadian Journal of Mathematics 43 (4) (1991), III.5, pp. 861–862. [Paper](https://doi.org/10.4153/CJM-1991-049-5)
