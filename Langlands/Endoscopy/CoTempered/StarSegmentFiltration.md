# The Jacquet expansion for segment induction

Fix a local field, table Jacquet data $D$, a label $\rho$ of rank $k$, a smooth representation $S$ of $\mathrm{GL}_{k\ell}$, two endpoint indices $p,q$ and two assignments $U,Z$ of residual constituent vectors to input irreducibles.

`SegmentFiltration` asks for the following data at every input $b$ of a residual group $H$. Normalized induction by $S$ uses a listed Levi with continuous projection. The resulting representation has a normalized Jacquet module at a listed Levi of GL rank $k$ whose radical is a limit of compact subgroups. A finite filtration of this Jacquet module has two distinct grades equivalent to tensors of $D.\mathrm{seg}(\rho,p)$ and $D.\mathrm{seg}(\rho,q)$ with representations of constituent vectors $U(b)$ and $Z(b)$ respectively. In the absence of a rank $k$ lower Levi of $H$, all other grades vanish. Otherwise a third grade is a `SegmentImage` of the lower Jacquet module, and all further grades vanish.

`StarSegmentFiltrationStatement` assumes this filtration, irreducibility of the inducing representation and both GL endpoint representations, and `InducedColumns` for $S$ and $A$. It gives `EndSeries`. The lower Jacquet module has a block expansion, and the Jacquet module after induction has the two endpoint blocks followed, up to permutation, by the lower blocks with $A$ applied to their residual vectors. No selection of a GL isomorphism class is required at this stage.

This is a refinement step for the derivative calculation in AGIKMS §7.5, pp. 131–132 and Appendix C, Theorem C.4.4(1), pp. 175–176. The geometric filtration and identification of its grades are inputs.
