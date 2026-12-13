# Whittaker comparison with two evaluation tuples

Let the number field be totally complex. Suppose two sections have `IsKPComplexSectionFactorization` for the same finite function and the same complex splittings. Their complex components are flat families $F_v,F'_v$ at $s_v$. Fix a continuous nontrivial adelic character trivial on the field with signed scales $b_v$, a finite cover element $g$, and arbitrary complex tuples $t,t'$. Write $J_{b,t}(F)$ for `kpScaledIntegral b t F` and $j$ for the adelic complex lift. On the Eisenstein convergence set `kpTranslatedWhittakerCrossRatio` gives

$$
 W(E(f,\nu))(g j(t))\prod_v J_{b_v,t'_v}(F'_v(s_v+\nu)) =
 W(E(f',\nu))(g j(t'))\prod_v J_{b_v,t_v}(F_v(s_v+\nu)).
$$

Here the cover has finite coefficient group, the additive adelic quotient is compact and the inducing data, local topologies and rational lift satisfy the displayed Lean hypotheses.

`kpTranslatedWhittakerUnfolding` applies the Borel Whittaker unfolding with the evaluation point on the right, using the same continuity, majorant and inducing laws as `KPFlatWhittakerUnfolding`. It expresses the result as `kpJacquetIntegral` at the identity of the function translated on the right.

For the integrand calculation choose restricted families $x_b,y$ lifting the inverse rational long Weyl element and $g$. The element to be evaluated is represented by $x_b n(Y)y$ times the family lifting $t$. At an infinite place the component of $y$ projects to the identity and hence commutes with the unipotent component. The complex coordinates are those of $x_b$ times the unipotent matrices times $t_v$. The central defects are those of $x_b y$, since right multiplication by the split matrices preserves the defect. Thus `kpTranslatedFinitePart` combines the finite restriction of $x_b n(Y)y$ with those defects, independently of $t$. Splitting the height and the character gives `kpTranslatedFiniteFactor` times the translated archimedean factor.

As in `KPComplexJacquetCrossRatio`, `kpTranslatedJacquetIntegral_swap` exchanges the archimedean factors in a pair of integrals using the additive projection onto the infinite coordinates. Taking the auxiliary finite function to be the indicator of integrality and applying `kpPlaceSetSplitIntegral_kpTranslatedArchFactor` twice gives the displayed formula after cancellation of the nonzero covolume constant. No Jacquet value has been divided out.
