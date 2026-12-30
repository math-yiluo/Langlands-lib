# Regular transfer along a finite place parabolic

Arthur, *A stable trace formula I*, §10, pp. 139–140, compares induction and transfer. This module assembles the local source and target computations at a finite place in the normalization of §1, pp. 17–21 and §4, p. 64.

`MeasuredRow` equips a correspondence of matching rational orbits with parabolic coordinates, a common centralizer and Iwasawa measure formula, and a radical Jacobian at each matched point. For a point $p$ with lift $p_G$, half modulus $\rho$ and Jacobian $d$, the scale is
$$
s(p)=w_M(p)\rho(p)d/w_G(p_G).
$$
The extension by zero off the matching set does not enter the comparison. `source` applies `Parabolic.Common.normalized` to the pointwise normalized constant term. The resulting orbital factor is one under the discriminant identity of `scale_one`.

Let $k$ be the scalar relating the measured target test to the transferred test on the designated component and $w_D(z)$ the target half-discriminant. `FactorLaw` requires
$$
k\,\Delta_M(z,p)s(p)=r\,\Delta_G(q,p_G)w_D(z)
$$
on matching points. When the discriminant identity holds, `factorLaw_of_normalized` obtains this from the transfer factor relation with multiplier $t$ and $k=t w_D(z)$. `change` divides by the positive target weight.

`finitePath` uses local constancy at the finite place for continuity of the source and computes the target by `OverPoint.finiteValues`. That computation uses the measured choice over the specified global point, the identification of the target component and reference point, common Haar measures, the scalar test identity and inclusion of all infinite places. Together with local matching and `FactorLaw` this gives a `FinitePath` to which `FinitePath.sum` applies. The orbit correspondence, local matching, geometric and measure data, and transfer factor relation remain inputs.
