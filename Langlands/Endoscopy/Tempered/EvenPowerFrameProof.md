# Constructing the even orthogonal frame

`Langlands.Endoscopy.EvenOrthogonal.evenPowerFrame` proves
`EvenPowerFrameStatement`. Use the entrywise supremum norm. The
ultrametric inequality makes this norm submultiplicative, so the strict
derivative rules for powers in a normed algebra apply.

Take the direction $Z(x)$ from `pfaffianDirection` for the symmetric
invertible Gram matrix of the rational model. Use it as the first column
of $C_x$, with $x^{2i+1}$ as the remaining columns. The relation
$(x^t)^k B=B(-x)^k$ puts each odd power in the Lie algebra. All columns
commute with $x$. Linear combination of these continuous columns gives a
continuous family of linear maps. Conjugation and dilation transform the
columns as stated by the Pfaffian law and the corresponding formulas for
powers. The sum of the doubled degrees is $2m+2m^2$.

The derivative of the Pfaffian coordinate follows by composing its strict
derivative on matrices with the inclusion of the Lie algebra. In the
strict differential of $\operatorname{tr}(x^{k+1})$ each of the $k+1$
terms has trace $\operatorname{tr}(x^ky)$ by cyclicity. Combining the
component derivatives proves strict differentiability and continuity.
Conjugation invariance follows from the determinant-one Pfaffian law and
cyclicity. Each component is homogeneous, so dilation preserves equality
of invariants.

For a nilpotent $x$ with $x^{2m}\ne0$, `evenRegularRank` gives
$x^{2m+1}=0$ and commutator rank $2m(m+1)$. The independence conclusion of
`pfaffianDirection` now gives injectivity of $C_x$. Rank-nullity and the
Lie algebra dimension $(m+1)(2m+1)$ show that the centralizer has dimension
$m+1$, so the columns span it. All derivative factors are nonzero in
characteristic zero. Thus the derivative kernel is exactly the trace
annihilator of the columns, as seen by testing on the coordinate vectors
and taking linear combinations. Apply `centralizerFrame` using
nondegeneracy of the trace pairing and closure under commutators to get
the claimed range and kernel and the nearby centralizers.
