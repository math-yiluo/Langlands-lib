# Endoscopic expansion at one elliptic Levi datum

## Statement

`IndividualGermExpansionStatement` treats one datum $i$ of the Levi transfers in `ComparisonInputs` over a nonarchimedean field of characteristic zero. Write $\tau_i$ for dual transfer on this datum, $A$ for its ambient data, $n$ for the full matrix centre index of the Levi datum, and $J$ for `C.E.integral C.stable`. The test quotients and dual transfers use the chosen Haar coordinates. Let $K$ be a filter on distributions on the stable Levi test quotient. The intended filter restricts to nearby geometric inputs of equisingular support. In the general criterion the target expansions and fibre hypotheses are required on the chosen filter. The stable rows are extended linearly as in `AmbientTransfers.individual`.

For each fixed ambient test class $f$ the conclusion is, eventually along $K$,

$$
 I^{\mathcal E}_M(i,\delta,f)
 = g_i(\delta)(f)+J(D.\mathrm{ordinary}(\tau_i\delta))(f)
    +\sum_l I^{\mathcal E}_{L_l}(g^{L_l,\mathcal E}_M(\tau_i\delta),f).
$$

The middle rows and lower germs in the sum are supplied by the `GermPairTerm` family. The top $g_i$ takes values in the local dual at $U.c$. It is the sum of dual transfers of the stable top terms $h_j$, weighted by $n/n_j$ for the matrix centre indices $n_j$ of the elliptic ambient data. This is the `endoscopicWeighted` normalization.

## Inputs for regrouping

`TargetGermCharts` requires an expansion of each stable target row with proper sum $R_j$ and top $h_j$ over a finite parameter set. It requires that matching rows approach the ambient centre and that the matching regular locus detects locally vanishing target tests. These are the hypotheses `RowsNear` and `Detects`.

`ProperGermFibres` uses one finite projection of the ambient parameters to parameters for each proper Levi. Its ambient entries are elliptic with the actual ambient centre indices, and every elliptic Levi index is nonzero. Eventually, the transfer of each $R_j(\delta)$ splits into contributions $Y(j,l)$ over proper Levis with elliptic projected parameter. For a fixed Levi $l$, `FibreGermValue` requires geometric inputs on the elliptic parameters $v$ there. The sum over lifts $j$ of $v$ with weights $n_{l,v}/n_j$ must equal the upper endoscopic integral on the corresponding input. The sum of those inputs with weights $n/n_{l,v}$ must be the prescribed lower germ. The distinguished Levi `none` uses the source ordinary projection, and each `some l` uses the lower endoscopic germ. The hypotheses concern fibre sums and the lower germs separately. The choices of inputs and contributions may depend on $\delta$.

## Origin and scope

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.6 (2)–(4), pp. 268–269, transfer the stable top terms and project the proper terms through intermediate Levi parameters. This criterion isolates the calculation in the argument for one elliptic datum, with the stable expansions of II.2.5 as input. It assumes the projection and fibre identifications and does not prove the geometric correspondence of parameters, the stable expansions, or descent through the sum of all Levi transfers. With trivial twist and character, the descended expansion is used on the endoscopic side of Arthur, *A stable trace formula III*, §3, (3.3), p. 30.
