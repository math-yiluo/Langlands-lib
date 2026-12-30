# Spherical dimension from ordinary regular double cosets

Let $L$ be a $q$-adic field and $v\in L^\times$ have order one. Write $G=\mathrm{GL}_{r+1}(L)$, $K_0=\mathrm{GL}_{r+1}(\mathcal O_L)$ and $I$ for the subgroup of $K_0$ with diagonal reduction. For a strictly decreasing integer tuple $d$, put $t_d=\operatorname{diag}(v^{d_i})$. The ordinary double-coset operator on $I$-fixed vectors is

$$
 D_I(t_d)w=\sum_{k\in I/(I\cap t_d I t_d^{-1})}\pi(k t_d)w.
$$

For any finite set $S$ of actual complex irreducible smooth admissible objects (`AutomorphicObject.{0,0}`), `exists_regularCellTrace` gives a single finitely supported family $a$ of complex coefficients such that for every $\pi\in S$,

$$
 \dim_{\mathbb C}\pi^{K_0}
   =\sum_{d\in\operatorname{supp}(a)}a(d)\operatorname{tr}_{\pi^I} D_I(t_d).
$$

The family can depend on $S$ and $v$. The equality concerns traces on this finite set. It imposes no condition on the $I$-fixed spaces of nonspherical members.

## From normalized tests to raw operators

This is a derived comparison of Library formulas. The normalization lemmas apply more generally over a nonarchimedean local field of universe zero, with $v$ of multiplicative valuation less than one. Write $D(t)$ for `kpWeylDiscriminantFactor`, the square root of the residue-normalized absolute value of the Weyl discriminant (`KPCharacterLift`).

* `kpRegularCellTest` in `KPRegularCellMatch` is $D(t_d)^{-1}1_{I t_d I}$. In `regularCell_characterSum_eq_trace` choose `RankinSelberg.normalizedCompactOpenHaar` with mass one on $I$. By `kpRegularCell_expansion` in `KPCellLattice` the character distribution on that test equals the sum `kpCellCharacterSum` over the multiset `kpCellExponents`. By `LevelHecke.distribution_doubleCosetIndicator_eq_trace_heckeOperator` in `Langlands.Shimura.LevelHeckeDistribution` the same value is $D(t_d)^{-1}\operatorname{tr}D_I(t_d)$. Both formulas carry the same level mass before normalization.
* Consequently `rawRegularCellCoefficients` sends normalized coefficients $c(d)$ to $c(d)D(t_d)^{-1}$. `rawRegularCellCoefficients_support` proves equality of supports. Indeed `kpCell_strict` gives strictly increasing valuations, `kpRegularCell_regular` applies to the diagonal itself, and `kpWeylFactor_regular` gives $D(t_d)\ne0$.
* On the trivial complex line, `LevelHecke.trace_heckeOperator_trivial` computes the raw trace as $[I:I\cap t_d I t_d^{-1}]$. Thus the normalized trace at unit level mass is that index divided by $D(t_d)$.

## Finite interpolation

`exists_regularCellTrace_of_spectrum` gives the formula with any function $b$ of `kpCellLinearSpectrum` on the left, provided $b(\mathrm{none})=0$. The proof uses `PositiveSpherical.isUniformizingElement_of_ord_eq_one` and `FML.Padic.ord_eq_host_ord_of_ne_zero` to pass from `FML.ord` to the multiplicative valuation bound and the integer order used in the count.

Take the union of the supports of all the exponent multisets for $S$. It is finite by `finite_exponents` in `KPFiniteCellProjection`. Apply `exists_kpSectionInterpolation` from `KPSectionInterpolation` once to this union. To evaluate the resulting coefficients on a member $\pi$, consider any tuple $z$ in opposite order, meaning weakly decreasing complex norms. `kpCellExponents_count_opposite` in `KPSphericalCellCount` gives multiplicity `kpWeylCount z` if $\pi$ has the spherical spectrum of $z$, and zero otherwise. Dividing by the nonzero count gives precisely the projection required by the interpolation theorem, even with repeated entries. `kpCellLinearSpectrum_eq_some` in `KPSectionFiniteTrace` identifies the spectrum condition with equality of the optional parameter. The normalized sum therefore gives $b$ on each object. Converting its coefficients as above gives the claimed raw sum.

In particular, the count theorem applies to nonspherical constituents of reducible principal series. Even if their $I$-fixed spaces are nonzero, all their opposite projections vanish. This argument uses no vanishing of individual raw traces.

Finally `sphericalDimension_eq_cellSpectrum` evaluates the dimension. An absent parameter forces the spherical space to be zero by `Unramified.sphericalSpectrumExistence`. A present parameter gives a nonzero spherical space by `HasSphericalSpectrum` and `IsSphericalConstituent` in `Unramified.PrincipalSeries`. Its dimension is one by `Unramified.sphericalFixedLine`. Taking $b$ equal to one at every present parameter and zero at the absent parameter proves `exists_regularCellTrace`.
