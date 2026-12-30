# Principal orbital sums under a determinant twist

This is the orbital counterpart of [PrincipalTwist](PrincipalTwist.md). Let $d$ be the identification of GL groups in `TwistTransport` and $\chi$ its determinant character. For a test $f$ on the second group, `send` is $(f\circ d)\chi$ on the first. The invariance $\chi\circ\theta=\chi$ implies

$$\chi(h^{-1}z\theta(h))=\chi(z).$$

Thus `TwistTransport.value` extracts the factor $\chi(z)$ from the quotient integral on a twisted orbit with representative $z$. It uses `Orbit.integrand_rep` from [PrincipalRowForms](PrincipalRowForms.md) and `Orbit.Corresponds.value_eq` from [SwapPrincipal](SwapPrincipal.md) for the remaining integral. The latter uses the prescribed discriminants, centralizer measures, and Haar measures.

For principal rows $R,S$, `RowTwist R S c` requires a bijection $p\mapsto p'$ of the GL terms with corresponding measured orbits, and the transfer-factor equation

$$\Delta_R(p)\chi(z_p)=c\,\Delta_S(p').$$

The unit $c$ is common to all terms of the row. `RowTwist.glForm` reindexes the finite sum to obtain $R_{\mathrm{GL}}(\operatorname{send} f)=cS_{\mathrm{GL}}(f)$. There is no hypothesis on the stable sides of the rows here. The existence of such a bijection and the transfer-factor equation need separate geometric justification in each application.
