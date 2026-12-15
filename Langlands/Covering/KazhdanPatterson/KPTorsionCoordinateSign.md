# The star sign in coordinates with a common even torsion limit

`BlockStar.torsionCoordinateSign` proves `TorsionCoordinateSign F r n`. Let $F$ be a characteristic-zero nonarchimedean local field in which $2$ is a valuation unit, and $n$ even. Suppose $g$ in $\mathrm{GL}_r(F)$ has regular semisimple $n$th power and acts by matrices $B_i$ in coordinates over finite extensions $L_i/F$ with valuations extending the base valuation. Assume there is a common sequence of positive even powers of the $B_i$ tending to scalar matrices $x_i$. The tuple of scalars must generate the product of the fields as an $F$-algebra and satisfy $x_i^m=1$ for some common $m$ with $v_F(m)=1$ in multiplicative notation. Then
$$
 \operatorname{kpStarSign}(g)=\prod_i \operatorname{kpStarSign}(B_i).
$$

The proof uses the defining factorization of `kpStarSign` from `MetaplecticStarMap`. The coordinate powers are regular semisimple by `regularSemisimple_scalarCoordinate`. Use the algebraic closure with its spectral norm. The continuity needed in `torsionCoordinateSpectrum` follows from the module topology on each finite extension. The resulting polynomial identity and coprimality give the multiset of base factors by `separatedFactorRestriction`. Negative evaluations from the same spectral comparison give `restrictedStarFactor` for each irreducible factor. Multiplication identifies the products of the individual sign factors.

For the remaining sign write $R$ for `kpRootSumDiscriminant`. The square identity `kpStarFactorNorms_of_regular_pow` from `KPStarSignScalarLawProof` identifies $R^2$ with the product of the second entry norms and gives nonvanishing. The valuation comparison in `restrictedStarFactor` therefore gives
$$
 v_F(R(g))^2 = v_F\left(\prod_i N_{L_i/F}R(B_i)\right)^2.
$$
The valuations are equal, so the ratio is a valuation unit. The quadratic symbol of $-1$ against this ratio is trivial by tameness. Multiplicativity and `symbol_norm` then give the product of the remaining coordinate signs.
