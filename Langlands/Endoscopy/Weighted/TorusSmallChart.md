# Exponential on a small open subgroup of a torus

`RationalLie.TorusChart.exists_chart` constructs a `SubgroupExp` from the Lie
space of a torus to its rational points over a nonarchimedean local field
$F$ of characteristic zero. On the source subgroup the function satisfies
`IsLieExponential`, the matrix exponential graph in every representation.
The argument uses the spectral estimates of `LocalExp` and the character
comparisons in `TorusExponentialProof`. It requires no lower bound on the
residue characteristic.

## Choosing the neighborhood

Take a finite Galois splitting field $E$ and embed it into an algebraic
closure of $F$. Equip the extensions with the spectral norm. The embedding
preserves this norm. For the residue prime $p$, use the positive radius
$R<1$ with $R^{p-1}=|p|$. For a character $\chi$ over $E$, write
$D_\chi(x)$ for its differential on the extended tangent vector and
$V_\chi(g)$ for its value on the extended point. Consider

$$
U=\{x:\ |D_\chi(x)|<R\text{ for all }\chi\},\qquad
W=\{g:\ |V_\chi(g)-1|<R\text{ for all }\chi\}.
$$

The character comparison for limits gives continuity of the differentials
and values. For each fixed vector or point the characters satisfying the
corresponding bound form a subgroup of the character lattice. For the
value bound this uses the estimate for a quotient of two units close to
one. Finite generation therefore reduces both conditions to finitely many
open conditions. Thus $W$ is an identity neighborhood. Additivity of each
differential in the vector and the ultrametric inequality make $U$ an open
additive subgroup.

## The graph and the two directions of the chart

For $x\in U$, the roots of the characteristic polynomial of each matrix
differential are differential values after extension. The strict radius
bound and the factorial estimate give convergence by `forward_spectral`.
`exists_rational_exp` supplies the unique rational point $f(x)$ on the
matrix graph. The function is extended by one outside $U$.

For $g\in W$ the corresponding character values control the roots on the
group side. `inverse_spectral` gives, in every representation $\rho$, a
matrix logarithm with exponential $\rho(g)$ and limit formula

$$\lim_{m\to\infty}p^{-m}\bigl(\rho(g)^{p^m}-1\bigr).$$

Applying `exists_tangent_limit` to the points $g^{p^m}$ yields a common
rational tangent vector $x$. Uniqueness of limits identifies its matrix
differentials with those logarithms. The character criterion for the
graph and `radius_of_hasSum` put $x$ in $U$, whence $f(x)=g$. This gives
the required neighborhood in the image. The forward spectral limit formula
also recovers every matrix differential from $f(x)$, proving injectivity
on $U$ by `tangent_ext`.

Finally the character criterion identifies $V_\chi(f(x))$ with the scalar
exponential of $D_\chi(x)$. The exponential addition formula on its ball
and uniqueness of the rational point give $f(x+y)=f(x)f(y)$ on $U$.
Continuity of the scalar exponential there gives convergence in every
character, hence in every matrix representation. A closed linear
embedding of the affine group then gives continuity on $U$ in the
rational point topology.
