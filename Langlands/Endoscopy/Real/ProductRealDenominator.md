# The compact Cartan denominator as a Vandermonde determinant

For the root order of `ProductRealCartan` put $b=N_O\bmod 2$,
$X(u)=u+u^{-1}$ and $Y(u)=u-u^{-1}$. The definition `denominator` is

$$
 \Delta(t)=\left(\prod_j Y(t_j)^b\right)
     \det\left(X(t_i)^j\right)_{i,j}.
$$

`denominator_eq` proves that this is the product of `roots` with the
half-sum monomial $\prod_j t_j^{j+b}$. Indeed, the two roots indexed by
$i<j$ give

$$
 t_j(1-t_j^{-1}t_i)(1-(t_jt_i)^{-1})=X(t_j)-X(t_i).
$$

There are $j$ such factors at $j$. Reversing the order of the two finite
products gives the Vandermonde determinant by `Matrix.det_vandermonde`.
The extra root when $b=1$ gives $t_j(1-t_j^{-2})=Y(t_j)$.

`flips` is the product of the inversion signs of a signed permutation $w$.
`orientation` multiplies its $b$-th power by the sign of the underlying
permutation. Since $X$ is invariant under inversion and $Y$ changes sign,
`denominator_act` gives $\Delta(wt)=\operatorname{orientation}(w)\Delta(t)$
by row permutation of the determinant. This identity holds on the entire
coordinate space, including points where the determinant vanishes.

For regular $t$, `denominator_ne` gives nonvanishing at every substitution.
`Chamber.expansion_mul` then clears the denominator of `expansion`, using
`Chamber.product` for the parameter monomial. The result is a sum of
monomials with exponents the ordered weights and coefficients
$c_w/\operatorname{orientation}(w)$. This calculation imposes no support
condition on the coefficients.
