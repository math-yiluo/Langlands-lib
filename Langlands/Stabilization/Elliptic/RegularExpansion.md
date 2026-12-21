# The character expansion on the regular elliptic locus

`RegularExpansionStatement` gives the unstarred strongly regular analogue of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), (9.6.1)–(9.6.5), pp. 394–395. It retains the central classes when the ambient group is a torus. These classes are strongly regular and are omitted from the starred sums of §9.5, p. 393. The explicit duality inputs are `GlobalTorusTateNakayamaStatement` for the obstruction and `TorusShaDualityStatement` for the count. The simply connected Hasse principle used in the first obstruction and count is `Langlands.GroupScheme.NumberFieldHassePrincipleStatement`, proved by `Langlands.GroupScheme.numberFieldHassePrinciple`.

For an adelic orbit $a$ above a reference stable class $z$, `RegularSetting.obs` selects a character by `RegularDatum.HasObstruction`. The statement includes satisfaction of that predicate. Uniqueness is the assertion of [GlobalObstruction](GlobalObstruction.md). For $p=(z,\kappa)$ the summand `weighted` and the sum `kappaOrbital` use

$$O_p^\kappa(f)=\sum_{a\text{ above }z}
\langle\operatorname{obs}(a),\kappa\rangle\,O_a^1(f).$$

The normalized integrals $O_a^1$ are defined in [RegularOrbitalData](RegularOrbitalData.md). The sign in (9.6.5) is one for torus centralizers. For a continuous compactly supported test, the statement asserts finite support both on pairs $(z,c)$ of stable and rational classes and on triples $(z,\kappa,a)$ before summation. Its classwise and global identities are

$$\sum_{c\text{ above }z}v_{T_0}O_c(f)=\tau_1(G)
\sum_{\kappa\in\mathfrak K(T_0/F)}O_{(z,\kappa)}^\kappa(f),
\qquad
T_e^{\mathrm{reg}}(f)=\tau_1(G)\sum_p O_p^\kappa(f).$$

The normalization comes from multiplying the character average by the size of a nonempty localization fibre. The ratio in [RegularFibreCount](RegularFibreCount.md) leaves $1/\tau_1(T_0)$ next to the original covolume $v_{T_0}$. All integrals use the given ambient measure. No evaluation of a canonical measure is needed for these equalities.
