# Monomial columns of an Arthur block

The parity calculation for good summands in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §§1.5 and 5.2](https://arxiv.org/abs/2410.13504v3) involves the irreducible $n$-dimensional representation of the Arthur copy of $\mathrm{SL}_2$. Here it is expressed by `GlobalGL.arthurEntry` in the monomial basis of $\operatorname{Sym}^{n-1}$.

`arthurColumn r` embeds the space of the first representation at the monomial $e_0^{n-1-r}e_1^r$. Coordinate evaluation proves injectivity and recovers a vector as the sum of its columns. For a `TensorFormula`, if the Arthur matrix carries one monomial to a scalar times another, summing in product coordinates gives the corresponding action on columns. Acting by the first factor alone therefore acts separately on each column.

The chosen torus element $\operatorname{diag}(2,1/2)$ multiplies column $r$ by $2^{n-1-r}/2^r$. The Weyl representative sending $e_0$ to $e_1$ and $e_1$ to $-e_0$ carries column $r$ to column $n-1-r$ with scalar $(-1)^r$. Both formulas follow by evaluating the coefficients of the transformed monomials.
