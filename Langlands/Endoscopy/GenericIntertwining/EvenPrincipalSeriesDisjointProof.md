# Weyl necessity for complex even special orthogonal principal series

`evenPrincipalSeriesDisjoint` proves `EvenPrincipalSeriesDisjointStatement` for every natural number $m$. Put $n=m+1$. If the normalized principal series attached to unitary character tuples $\chi,\chi'$ for $\mathrm{SO}_{2n}(\mathbb C)$ are equivalent through a continuous linear isomorphism, then for some permutation $\sigma$ of the $n$ pairs and an even number of reversal choices $\varepsilon_i$,

$$\chi'_i(z)=\begin{cases}
\chi_{\sigma(i)}(z)^{-1}&\varepsilon_i=\mathrm{true},\\
\chi_{\sigma(i)}(z)&\varepsilon_i=\mathrm{false}.
\end{cases}$$

## From equivalence to a diagonal conjugation

`EvenLeviCharacter` applies the abelian Levi trace comparison of `AbelianLeviDisjoint` using the connected realization in `ComplexSpecialHull`. It supplies one $g$ in the special orthogonal group. For every $t\in(\mathbb C^\times)^n$, the diagonal element $x(t)$ with entries $t_i$ and their reversed inverses belongs to the Levi by `diagonal_mem_evenSO` and the scalar split criterion. Its conjugate $y=gx(t)g^{-1}$ lies in the Levi and the product character of $\chi$ at $y$ equals that of $\chi'$ at $x(t)$.

## Keeping track of the permutation

The entry $(i,j)$ of $yg=gx(t)$ shows that $g_{ij}\ne0$ forces $y_{ii}$ to equal the $j$-th torus weight at $t$. Thus two nonzero entries in the same row would give identical weight functions. By `eq_of_weight_sp` their column indices agree. Since $g$ preserves the antidiagonal form and has determinant one, `even_signed_support` in `EvenMonomial` gives an even signed permutation with a nonzero entry in row $p(j)$ of column $j$ for every $j$.

For a first coordinate $i$, take column $i$ if the pair is preserved and the reversed column if it is reversed. In both cases the corresponding row is the first coordinate of pair $\sigma(i)$. The entry there in $y$ is $t_i$ or $t_i^{-1}$ according to $\varepsilon_i$. Set $t_i=z$ and every other component equal to $1$. Only one factor survives in each product character, yielding the stated identity for all $i,z$.

The argument includes $m=0$. There is then only one pair, and parity forces its reversal choice to be false, so the two characters agree.
