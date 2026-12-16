# From the index to the spectral discriminant

`spectralDiscriminant` proves the numerical identity of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.6, pp. 45–46. Put $O=k[[t]]$ and write $B^\flat$ for the normalization of $B=O[X]/(P)$ in the generic algebra.

## The normalization basis

Use `spectralNormalization` to decompose $B^\flat$ as a product of rings of integers. If the field degrees are $n_i$, their sum is the rank $r$, so each is positive and at most $r<p$. Take a basis on each factor and form the basis supported on single factors. By `productDiscriminant` its trace discriminant is the product of the separate discriminants. `tameBranchDiscriminant` gives their orders as $n_i-1$. The sum of these orders is $r-s$ because the factors are indexed by the $s$ connected components. Transporting the basis back to $B^\flat$ and reindexing it by $\operatorname{Fin}(r)$ preserves this discriminant.

## Comparing the two lattices

Let $M$ represent the inclusion $f:B\to B^\flat$ from the power basis to the normalization basis. Injectivity from `spectralOrder` allows `powerSeriesIndex` to give finite dimension $\delta$ for the cokernel over $k$, its $O$-length $\delta$, and $\operatorname{ord}_t(\det M)=\delta$. This also implies finite length and $\det M\ne0$.

For $x\in B$, write $X$ and $Y$ for the multiplication matrices of $x$ and $f(x)$. The relation $MX=YM$, the adjugate identities and cyclicity of matrix trace give

$$\det(M)\operatorname{tr}(X)=\operatorname{tr}(\operatorname{adj}(M)MX)=\det(M)\operatorname{tr}(Y).$$

Cancel the nonzero determinant. Applying this trace equality to products of basis vectors identifies the trace discriminant on $B$ with that of the image family in $B^\flat$. Changing coordinates multiplies the normalization discriminant by $(\det M)^2$. Finally `monogenicDiscriminant` identifies the power basis discriminant with `P.discr`. Taking orders yields $2\delta+(r-s)=\operatorname{ord}_t(\operatorname{discr} P)$.
