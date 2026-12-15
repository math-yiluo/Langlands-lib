# Squares of diagonal involutions in local Bruhat coordinates

`KPTraceCoverData.diagonalSection` transports the normalized Bruhat section on the diagonal torus to the local cover at an arbitrary place. It projects to the given diagonal matrix by `kpNumberFieldLocalBruhatEquiv_right`.

Let $H$ denote the Weil Hilbert pairing at the place and $c$ the determinant twist. When $t_0^2=t_1^2=1$, the section value squares to the central image of
$$H(t_0,t_1) H(t_0t_1,t_0t_1)^c.$$
This follows by multiplying two section values using `kpNumberFieldLocalBruhatCocycle_diagonal`. The resulting matrix is the identity, and the ordered pairs in the torus formula reduce to $(0,1)$. The change of coordinates preserves central coefficients by `kpLevelNormalizedBruhatEquiv_inl`. In particular the coefficients for $-I$ and $\operatorname{diag}(-1,1)$ are respectively $H(-1,-1)$ and $H(-1,-1)^c$.
