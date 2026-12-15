# Matched trace density with decay on contracting double cosets

Let $F$ be a characteristic-zero nonarchimedean local field, $s=r+1$, $n>0$, and $p$ the projection of the cover of $\mathrm{GL}_s(F)$ defined by the product of a central cocycle $\kappa$ with the determinant twist for $H,c$. Fix a faithful coefficient character $\varepsilon$, local splitting data and Haar measure $\nu$ on the cover. For a smooth irreducible square-integrable linear representation $\pi$, `kpContractingMatchedDensity` proves `KPContractingMatchedDensityStatement`. The pushforward $\mu=p_*\nu$ is Haar. There is a locally integrable density $\theta$ on the cover satisfying

$$
\int \widetilde f(g)\theta(g)\,d\nu(g)=|n|_F^s\,\Theta_{\pi,\mu}(f)
$$

for all pairs in `PowerTransfer.AveragedMatch` with these parameters. There is a neighborhood $U$ of the identity such that for every standard maximal parabolic with block shape $B$ and every compact open subgroup $K\subseteq U$ satisfying `HasKPBlockIwahoriContractions` for $B$,

$$
q^k\int \operatorname{kpContractingTest}(\nu,K,t,k)(g)\theta(g)\,d\nu(g)\longrightarrow 0.
$$

Here $t$ is `kpLeviPrefixUniformizerPower` for the first block and $q$ is its `kpBlockJacquetCharacter` value. The limit concerns the cover integral directly. Existence of matching linear tests for these double cosets is a separate question.

This internal deduction starts with `kpInvariantTraceDensity` and takes $U$ to be the inverse image of the unit-slope neighborhood. Every positive power of $t$ is central in the covered Levi and has strictly ordered block valuations. Thus the contraction hypotheses hold at $K$ and at arbitrarily small subgroups by `exists_kpBlockIwahoriContractions`. The inverse Weyl factor pulled back along $p$ is measurable by continuity before inversion, is conjugation invariant, and is locally integrable by testing `kpDiscriminantTestMass_integrable` on compact clopen neighborhoods. With this function as majorant at the first translate, `kpMaximalDensityDecay` gives the two pointwise hypotheses of `kpContractingDomination`, yielding the limit.
