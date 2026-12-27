# The stable expansion by subtraction

`StableGermExpansionStatement` concerns the stable integral of an inner triplet over a nonarchimedean local field of characteristic zero, for a fixed system $Z$. Write $I$ for the underlying invariant integral, $S$ for the stable integral `S.integral Z`, $D_0$ for the ordinary Shalika projection at $D.c$, and $N$ for `D.near (stableEquisingularSupport L S.levi)`.

Suppose the invariant expansion on equisingular inputs has top term $g$ and intermediate terms $I_l\circ k_l$. Write $s_l$ for the chosen lower germs `(m l).g` and $S_l$ for the corresponding upper stable integrals. For each nonidentity elliptic parameter $j$ assume `TargetGermCharts` along $N$ for the extension of the smaller stable integral, with entire proper part $R_j$ and top $h_j$. This includes localization and detection for transfer of the top terms. The resulting top is

$$ s=g-\sum_j i_j\,\tau_j h_j, $$

where $\tau_j$ is dual transfer and $i_j$ is `endoscopicFactor` with numerator one and denominator the matrix centre index. The conclusion gives support at $U.c$ and, for each test class $f$, eventually along $N$,

$$ S(\delta)(f)=s(\delta)(f)+S(D_0\delta)(f)+\sum_l S_l(s_l(\delta))(f). $$

Every other supported top completing the same expansion agrees with $s$ as a germ of distributions.

## What the fibre hypotheses supply

`StableProperGermFibres` adjoins the identity `none` to the ambient parameter set. Its coefficient is one and it projects to elliptic parameters at all intermediate Levis. The other columns have the actual ambient centre indices. The projection, the intermediate parameter sets, ellipticity and nonzero indices for elliptic intermediate parameters are supplied. The diagonal at the original Levi is treated outside this projection.

For nearby stable equisingular inputs there must be a table $Y$ with the following properties.

* Its identity column consists of $S_l(s_l(\delta))$.
* For each other column, $\tau_j R_j(\delta)$ is the sum of the transferred smaller row evaluated on $D_0\delta$ and the entries at elliptic projections. The same extension of that row occurs in the definition of $S$.
* For each $l$, the sum on a fibre over an elliptic parameter $v$, weighted with that parameter's centre index as numerator, equals the endoscopic integral for $C_l$ at a geometric input $u_v$. The lower weighted sum of these $u_v$ is $k_l(\delta)$.

The families $C_l$ must be selected by the system domain and have inner rows `(m l).rows`. The comparison hypothesis is `LocalInductionHypotheses` for that domain's assertion. Only its clause for larger Levis is used. The table identities, lower inputs and individual expansions are hypotheses. The conclusion does not include stability of $s$.

## Origin

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.4 (1), p. 264, defines the top by subtraction. II.2.5 (i), pp. 264–267, treats the expansion before proving that the top is stable. The projection and fibre hypotheses encode the regrouping in (5)–(6) of that proof. This is a distributional step for the ordinary stable source in Arthur, *A stable trace formula III*, §3, pp. 34–35, (3.5)–(3.6). The general endoscopic Levi datum and the expansion into individual basis coefficients in Arthur's formulas are outside this statement.
