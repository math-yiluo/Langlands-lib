# Diagonal rays of the archimedean general linear groups

`diagonalPair` is a minimal [parabolic pair](../../Representation/RealReductive/Parabolic.md)
for the matrix realization of $\mathrm{GL}_n(F)$ with the identity embedding
into the units and dagger given by conjugate transpose. The split Lie
algebra is the image of `realDiagonal` on real vectors. The regular
matrix has diagonal entries $0,1,\ldots,n-1$, so positive roots correspond
to entries below the diagonal. This choice gives a positive half-sum on
nonconstant increasing diagonal directions, as used for the scaling in
[real standard module asymptotics](../../Representation/Archimedean/RealLanglandsDominanceAsymptotics.md).
It is useful for comparing coefficient decay with the exponents of the GL
factors in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[§§1.7 and 2.5](https://arxiv.org/abs/2410.13504).

The commutator of a real diagonal matrix with a matrix $Y$ has entries
$(x_i-x_j)Y_{ij}$. Thus any matrix commuting with the regular element is
diagonal. A dagger-fixed diagonal matrix has real entries, proving
maximality and `diagonalPair_minimal`.

The same commutator formula shows that every nonzero entry of a root
vector determines its root. For $i\ne j$ the form $x_i-x_j$ determines
the ordered pair, by testing on the coordinate vectors. Projection to
the $(i,j)$ entry is a real linear equivalence from its root space to
$F$, since the matrix supported at that entry realizes any value.
This proves `finrank_entryRoot`.

Writing $d=\dim_{\mathbb R} F$, `diagonalPair_rho` yields

$$
\rho(\operatorname{diag} x)=\frac d2\sum_{j<i}(x_i-x_j)
=d\sum_{i=0}^{n-1}x_i\left(i-\frac{n-1}{2}\right).
$$

The first equality reindexes the half-sum with multiplicities using
the entry roots. For the second, `diagonalRho_eq` counts the smaller
and larger indices separately. The formulas include the empty sum in
rank zero.
