# Factoring the selected columns

`Langlands.RealReductive.coordinateMinor_rules` proves `CoordinateMinorStatement`. Write $C_p(T)=1+(T-1)P$ for the map whose determinant is the principal minor. It agrees with $T$ on the selected subspace and fixes all unselected basis vectors. If $T$ preserves that subspace these two descriptions give $C_p(ST)=C_p(S)C_p(T)$ on every basis vector.

For an unselected $i$ the map $C_{\{i\}}(T)$ fixes the entire selected subspace. Thus adjoining $i$ to $p$ gives $C_{\{i\}}(T)C_p(T)$. The determinant of the left factor is coordinate $i$ of $Tb_i$, by Cramer's formula for the identity matrix with one column replaced. This coordinate is $a$ since $Tb_i-a b_i$ belongs to the original subspace. Both identities now follow by multiplying determinants.
