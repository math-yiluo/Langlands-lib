# Proof of existence of inducing sources

The theorem `Langlands.Stabilization.Spectral.inducingSources` proves `InducingSourcesStatement` of the module `Langlands.Stabilization.Spectral.InducingSources`. The two conjuncts of the statement are proved separately.

## Common induction data

Let $G$ be connected reductive over the number field $F$ and smooth of relative dimension $d$. The identity $G\to G$ is a parabolic subgroup (`IsConnectedReductive.isParabolicSubgroup_id`) and a closed immersion. Applying `goodPositionIwasawaCompact` to it gives a standard parabolic family $\mathcal F$ of $G$ and a maximal compact subgroup $K$ of $G(\mathbb A)$ with $P_0(\mathbb A)K=G(\mathbb A)$ for the minimal standard parabolic $P_0$ of $\mathcal F$. `affineLinearEmbeddingStatement` supplies a closed matrix representation of $G$, and `adelicDifferentialCommutator_of_smooth` gives the differential identity for the given smoothness of relative dimension $d$. These fields form induction data $D$ with $D.d=d$ by construction.

For `HasCommonIwasawa D`, let $p:P\to G$ be a rational parabolic with a rational Levi $l:M\to P$. `exists_isSplitComponent` gives a split component $a:A\to M$, and `parabolicRootPresentationExistence` gives a root presentation of $(p,l,a)$. `StandardParabolicFamily.isIwasawaCompact_of_presentation` deduces $p(P(\mathbb A))K=G(\mathbb A)$ from the Iwasawa factorization for $P_0$ and this presentation.

## Inducing sources

Let $D$ be induction data satisfying `HasCommonIwasawa D`, and let $p:P\to G$ and $l:M\to P$ be as in the statement. As above there are a split component $a$ of $M$ and a root presentation $r$ of $(p,l,a)$. `IsRationalLeviSubgroup.exists_unipotentRadical_retraction` gives a geometric unipotent radical $i_U:U\to P$ and a retraction $\pi:P\to M$ with $\pi\circ l=\mathrm{id}_M$. The composite $U\to P\to G$ is a closed subgroup, being a composite of closed subgroups, so it is a closed immersion and $U$ is affine. By `ParabolicRootPresentation.rationalCharacters_free_finite` the rational character lattice of $P$ is finitely generated, so the real character parameters `RealCharacterParameter F P` form a finite-dimensional real vector space. The coordinate isomorphism of `Module.finBasis` is the chart $\mathbb R^n\cong$ `RealCharacterParameter F P`.

The definition `inducingSource` assembles an `InducingParabolic D M` from these data, the presentation $r$ and the Iwasawa factorization $p(P(\mathbb A))D.K=G(\mathbb A)$ given by `HasCommonIwasawa D`. It follows the construction of the module `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.GLTwoBorelsProof` for arbitrary presentations and charts. Its remaining fields are supplied as follows.

- The inclusion of the maximal split torus of the presentation is a monomorphism, and its relative Weyl group is finite (`IsConnectedReductive.finite_relativeWeylGroup`).
- The private lemma `factor_mono` shows that the factor map between the split tori of the presentation is a monomorphism: its composite with the inclusion of the maximal split torus equals $A\to M\to P\to G$, a composite of monomorphisms (the central split torus $A$ and the closed subgroups $M$ of $P$ and $P$ of $G$), and a map whose composite with another is a monomorphism is itself one.
- `ParabolicRootPresentation.isIso_subgroupMultiplication` gives the product decomposition $M\times U\cong P$.
- `iwasawaCompatibleMeasureExistence` supplies a Haar measure on $M(\mathbb A)$ compatible with the Iwasawa decomposition for $D.K$.
- The lemma `GLTwoBorelsProof.exists_cutoff` supplies the cutoff: the normalized smooth bump function of radii $1$ and $2$ centred at the origin of $\mathbb R^n$ is continuous, compactly supported, nonnegative and of integral one.

The source keeps the given maps $l$ and $p$, so its composite embedding of $M$ in $G$ is $p\circ l$ itself and the required equality holds by reflexivity.
