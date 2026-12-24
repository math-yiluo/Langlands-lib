# Central measures after splitting off the positive real factor

In rank $r+1$ write $X$ for the centre of the determinant norm one linear group and $Y$ for the centre of the covering group modulo the lifted positive scalars. Let $q=n/\mathrm{kpCenterDegree}(r+1,n,c)$ and let $\pi:Y\to X$ be `quotientCentreProjection`.

For S-finite Borel measures $\nu,\rho$ on $X,Y$, respectively, `ProjectedQuotientCentres` is the relation
$$
\pi_*\rho=q^{-1}(x\mapsto x^q)_*\nu.
$$
`ProjectedSplitCentresStatement` says that this relation implies `ProjectedSplitCentres` for every Haar measure $\alpha$ on the positive real factor. Thus the two full centre integrals of the pullbacks of a continuous real function on adelic GL by projection and powering agree.

## Proof

Surjectivity of the quotient projection ensures that it sends central elements to central elements. Its restriction to the centre is proper by the closed embedding of the centre and properness of the ambient projection. Over a totally complex field `proper_normOneCentre_pow` also proves properness of positive powers on $X$ by using the closed slice at split coordinate one in the full linear centre.

The quotient projection is compatible with the split coordinates. On the first coordinate it preserves determinant norm and on the second it is the norm-one projection. Powering on the linear centre acts by powering both coordinates. `kpTrace_positive_map_pow` gives $(t\mapsto t^q)_*\alpha=q^{-1}\alpha$. Thus the quotient identity makes the two pushforwards of product measures equal by `Measure.map_prod_map`, moving the scalar from one factor to the other. Integrating in the split coordinates gives the required equality.
