# Local Casimir pairing for distributions

Let $C$ be `compactCasimirTestAction` and let $a$ be a distribution in the
compact-finite distribution algebra satisfying $aC=\lambda a$ for real
$\lambda$. For a test $p$ set `distributionDualTest` equal to
$u=\overline{p*a}$. By the transpose identity of `RightDistributionConvolution`,
\[
  \langle u,f\rangle = \int p(x)(af)(x)\,d\mu(x).
\]
Symmetry of $C$ and this formula give $Cu=\lambda u$ by testing against all
smooth tests, in particular against the difference of the two sides. Right
compact invariance of the Cartan radius shows that $u$ stays in any Cartan
tube containing the support of $p$.

Let $A$ be `casimirWaveAverageOnTests` for this eigenvalue and profile
$\alpha$. Assume $q$ is a smooth test satisfying the full Casimir equation
$\Omega q=zq$ throughout the tube of radius $1+(\alpha.\mathrm{radius}+1)$.
Then `distribution_at_one_wave_of_local_casimir` gives
\[
 (a(Aq))(1)=\widehat\alpha(z)(aq)(1),
\]
where $\widehat\alpha$ denotes `CasimirMultiplier.transform`.
Indeed, `CartanWaveCompactPairing` gives the equality after integration
against each $p$ supported in the unit tube. This tube contains a neighborhood
of the identity by continuity of the Cartan radius. Multiply arbitrary tests
by a smooth cutoff supported in the tube and equal to one at the identity.
The fundamental lemma for smooth tests in `LieGroupIntegrationByParts`
then gives the pointwise equality there.
