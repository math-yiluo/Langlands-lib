# A finite index test for the mass of the covering stabilizer

This is an internal comparison of the product convention and the standard Lie convention in the descent of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4. Write $j:H\to G$ for the continuous map with normal image, $K$ and $J=j^{-1}(K)$ for the compact open units, and $T$ and $S$ for stabilizers related by the chart at $a$. Write $U$ and $V$ for their largest compact subgroups. The two ambient units and $U$ have mass one. The quotient measures satisfy `NormalizedHaar`.

`StabilizerUnits.original` is the index in $U$ of the stabilizer of $aK$ in $T$. `covering` is the index in $V$ of $S\cap J$. If the original integral orbit has $b$ distinct pieces under the covering unit, `measure` proves

$$[U:T\cap aKa^{-1}]\,d s(V)=b\,[V:S\cap J].$$

The original quotient mass is its stabilizer index by the double coset calculation. The partition formula identifies it with $b$ times the covering quotient mass. Multiplication by $d s(V)$ and the product formula for the open subgroup $J$ give the displayed identity. The piece containing the starting point supplies nonemptiness and the chart proves finiteness. The open subgroup formula also gives nonzero covering quotient mass. Thus the original index is positive, so cancellation in the extended nonnegative reals proves `compact_iff`. This is an equivalence with a finite index equality, with no assumption that the covering stabilizer already satisfies the standard convention.
